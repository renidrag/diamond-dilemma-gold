"""CPU search for Diamond Dilemma Gold. Choose an example, a short sample or all 48 openings."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from solution.model import board_text, images, profile, require
from solver.tables import make_tables

# Packed choices from the recorded examples. No complete board is an input.
# The first value is twice the opening class. Each later value is a pose
# on the next seat selected by the search. No guesses are skipped in --all.
DEMO = (80, 792, 227, 542, 374, 708, 723, 888)
EDGE_DEMO = (80, 792, 227, 708, 888, 329, 542, 374, 916, 196, 161)
EARLY = frozenset(range(6)) | frozenset(range(15, 21))
MASK = (1 << 64) - 1


@dataclass(frozen=True)
class Job:
    path: tuple[int, ...]
    key: int = 0


@dataclass
class Result:
    initial: int
    visits: int
    trials: int
    fingerprint: int
    children: list[Job]
    boards: list


def compile_solver(directory, *, corners):
    src = HERE / "src"
    compiler = ["cc", "-O3", "-std=gnu11", "-Wall"]
    if corners:
        subprocess.run([*compiler, src / "corners.c", "-o", directory / "corners"], check=True)
    binary = directory / "search"
    subprocess.run([*compiler, src / "geometry.c", src / "bridges.c", src / "search.c",
                    "-o", binary], check=True)
    return binary


class Solver:
    def __init__(self, directory, mode, *, isolate_workers=False):
        self.mode = mode
        self.isolate_workers = isolate_workers
        if mode == "discovery":
            mode = "original"
        self.binary = compile_solver(directory, corners=mode != "original")
        self.source, self.words, self.table = make_tables(mode, directory)

    def run(self, job, limit, trace=None):
        """Charge an attempted placement at its parent, a visit at its child."""
        mode = self.mode
        if mode == "original" and job.path[0] // 2 in EARLY:
            mode = "archive"
        cmd = [self.binary, mode, self.source, self.table, str(limit), str(job.key)]
        if trace is not None:
            cmd.extend(["--trace", trace])
        lines = subprocess.check_output([*cmd, *map(str, job.path)], text=True,
                                        start_new_session=self.isolate_workers).splitlines()
        require(lines and lines[0].startswith("R ") and lines[-1].startswith("W "),
                "incomplete worker output")
        actual = int(lines[0][2:])
        require(not job.key or actual == job.key, "boundary mismatch")
        visits, trials, full, fingerprint, pending = map(int, lines[-1].split()[1:])
        children, boards = [], []
        for line in lines[1:-1]:
            tag, *data = line.split()
            values = list(map(int, data))
            if tag == "P":
                key, *path = values
                child = Job(tuple(path), key)
                require(len(path) > len(job.path) and child.path[:len(job.path)] == job.path
                        and 0 < key <= MASK, "invalid transfer")
                children.append(child)
            elif tag == "B":
                depth, before, *values = values
                require(1 <= depth <= 160 and len(values) == 2*depth + 160, "terminal size")
                chosen = list(zip(values[:2*depth:2], values[1:2*depth:2]))
                poses = values[2*depth:]
                require(len({x for x, _ in chosen}) == depth and
                        all(0 <= x < 160 and poses[x] == p for x, p in chosen), "terminal path")
                boards.append((depth, before, tuple(divmod(p, 6) for p in poses)))
            else:
                raise ValueError("unknown worker output")
        require(0 < visits <= limit and full == len(boards) and pending == len(children)
                and (not pending or visits == limit), "invalid work totals")
        return Result(actual, visits, trials, fingerprint, children, boards)


def traverse(solver, roots, workers, quota, *, sample=False, trace=None, report=None):
    """A worker failure aborts the computation. A sample never closes its exits."""
    fingerprints = visits = trials = offered = finished = outstanding = 0
    seen = {job.path for job in roots}
    require(len(seen) == len(roots), "duplicate initial job")
    pending = list(roots)
    last = time.monotonic()
    terminals = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        running = {}
        while pending or running:
            while pending and len(running) < workers and not (report and report.stopping):
                job = pending.pop()
                running[pool.submit(solver.run, job, quota, trace)] = job
            if not running:
                require(report and report.stopping, "unfinished queue")
                outstanding += len(pending)
                break
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                job = running.pop(task)
                result = task.result()
                if report and result.boards:
                    report.receive(job, result.boards)
                finished += 1
                visits += result.visits
                trials += result.trials
                fingerprints = (fingerprints + result.fingerprint) & MASK
                terminals.extend(result.boards)
                for child in result.children:
                    require(child.path not in seen, "duplicate transfer")
                    seen.add(child.path)
                    offered += 1
                    if sample:
                        outstanding += 1
                    else:
                        require(trace is None, "recorded example unexpectedly split")
                        pending.append(child)
            if time.monotonic() - last >= 60:
                print(f"{visits:,} visits, {finished:,} jobs, {len(pending) + len(running):,} pending",
                      flush=True)
                last = time.monotonic()
    require(len(roots) + offered == len(seen) == finished + outstanding, "job accounting")
    print(f"{visits:,} visits, {trials:,} trials, {finished:,} jobs, {outstanding:,} pending")
    print(f"Trial fingerprint {fingerprints}")
    return visits, trials, fingerprints, terminals


def save_answer(folder, copies, record):
    """Make the final directory visible only when all ten boards are on disk."""
    with TemporaryDirectory(dir=folder.parent, prefix=".saving-") as tmp:
        stage = Path(tmp) / folder.name
        stage.mkdir()
        files = {f"board-{i}.txt": board_text(copy) for i, copy in enumerate(copies)}
        files["answer.json"] = json.dumps(record, indent=2) + "\n"
        for name, text in files.items():
            with (stage / name).open("x", encoding="utf-8") as f:
                f.write(text)
                f.flush()
                os.fsync(f.fileno())
        require(not os.path.lexists(folder), "answer folder already exists")
        stage.rename(folder)


class Report:
    """Only the coordinator validates, numbers and saves returned boards."""
    def __init__(self, solver, output, scope):
        self.solver, self.output, self.scope = solver, output, scope
        self.catalogue_hash = sha256(solver.source.read_bytes()).hexdigest()
        self.found = set()
        self.stopping = 0

    def stop(self, signum, frame):
        # Finish in-flight jobs, including any save already under way.
        if not self.stopping:
            self.stopping = signum
            try:
                os.write(2, b"Stop requested. Finishing active jobs.\n")
            except OSError:
                pass  # A closed terminal must not interrupt an answer save.

    def receive(self, job, boards):
        utc = datetime.now(timezone.utc).isoformat(timespec="milliseconds")
        for depth, before, board in boards:
            loops = profile(self.solver.words, board)
            message = (f"{utc} Full board in {depth} decisions, {before} pieces before the last. "
                       f"Circuits (segments, pieces) {loops}")
            if self.solver.mode != "edges" and len(loops) != 1:
                print(message, "Rejected by the single-loop rule.", flush=True)
                continue
            copies = tuple(images(board))
            key = min(copies)
            require(len(set(copies)) == 10 and key not in self.found, "unexpected symmetry duplicate")
            for copy in copies:
                require(profile(self.solver.words, copy) == loops, "rotated board")
            if self.output:
                folder = self.output / f"answer-{len(self.found) + 1}"
                record = dict(reported_utc=utc, mode=self.solver.mode, requested_scope=self.scope,
                              catalogue_sha256=self.catalogue_hash, job_prefix=job.path,
                              decisions=depth, placed_before_last=before, circuits=loops)
                save_answer(folder, copies, record)
                print(message, f"Saved ten rotations in {folder}", flush=True)
            else:
                print(message, board_text(board), sep="\n", flush=True)
            self.found.add(key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group(required=True)
    scope.add_argument("--example", action="store_true", help="one selected subtree")
    scope.add_argument("--sample", action="store_true", help="up to 163 visits per opening")
    scope.add_argument("--all", action="store_true", help="exhaust all 48 openings (long computation)")
    parser.add_argument("--mode", choices=("gold", "original", "edges"), default="gold")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--output", type=Path, help="new directory for all ten rotations of each answer")
    args = parser.parse_args()
    if not 1 <= args.workers <= (os.cpu_count() or 1):
        parser.error("choose a worker count within the number of logical CPUs")
    if args.output:
        args.output.mkdir(parents=True)
    elif args.all:
        Path("build").mkdir(exist_ok=True)
        args.output = Path(mkdtemp(prefix=f"{args.mode}-", dir="build"))
    if args.output:
        print(f"Answer directory: {args.output}", flush=True)
    if args.example:
        root = EDGE_DEMO if args.mode == "edges" else DEMO
        roots = [Job(root)]
        print(f"{args.mode} example only. {len(root)} explicit choices supplied: {root}", flush=True)
    else:
        roots = [Job((2*k,)) for k in range(48)]
        print(f"{args.mode}, piece 23 on face zero, 48 classes, ten rotations, no reflections.",
              flush=True)
    with TemporaryDirectory() as tmp:
        solver = Solver(Path(tmp), args.mode, isolate_workers=True)
        scope_name = "example" if args.example else "sample" if args.sample else "all"
        report = Report(solver, args.output, scope_name)
        signal.signal(signal.SIGINT, report.stop)
        signal.signal(signal.SIGTERM, report.stop)
        trace = Path(tmp) / "trace" if args.example and args.mode == "original" else None
        result = traverse(solver, roots, args.workers, 163 if args.sample else 150_000,
                          sample=args.sample, trace=trace, report=report)
        print(f"Accepted arrangements up to rotation in this scope: {len(report.found)}", flush=True)
        if report.stopping:
            print("Stopped early. Saved answers retained. Search incomplete.", flush=True)
            raise SystemExit(128 + report.stopping)
        if trace:
            from discovery.record import EXAMPLE, frame
            source = (EXAMPLE / "frame.z").read_bytes()
            require(sha256(source).hexdigest() ==
                    "69225b1f1522d8b91a1c5db5b5053567d81c3909692bf55c0f2b3de993f38994",
                    "example record hash")
            meta, body = frame(source)
            require(trace.read_bytes() == body and list(result[:3]) == [*meta[1][:2], meta[1][3]],
                    "worker and recorded tree disagree")
            print(f"Matched all {len(body):,} bytes of the recorded decision stream.")
    if args.all:
        print("All 48 opening classes exhausted.")
    elif args.sample:
        print("Sample only. Unfinished subtrees have been left open.")
    else:
        print("Only the selected subtree was exhausted.")


if __name__ == "__main__":
    main()
