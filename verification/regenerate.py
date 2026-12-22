"""Reconstruct the proposed decisions from the public CPU search and the cut points.

The historical solver recorded every attempt. Only retained children,
branch choices and job transfers enter the proof. Reconstruct them using
the same order, translating the fresh trace with the original converter.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from struct import iter_unpack, pack
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solver.solve import EARLY, Job
from solution.model import require


def start(path):
    """A path has one depth byte, then a seat byte and a two-byte pose per choice."""
    pairs = list(iter_unpack("<BH", path[1:]))
    x, p = pairs[0]
    require(len(pairs) == path[0] and x < 16 and p // 6 == 22, "opening")
    return Job((6*x + 2*((p % 6)//2), *(q for _, q in pairs[1:])))


def generate(solver, records, batch, book, workers, directory, translator, pin):
    """Only the path to each starting position and the quota are given to the C solver."""
    jobs = list(records.split_book(book))
    archive = batch["archive"]
    if archive is not None:
        require(archive in EARLY and all(not deferred for _, deferred in jobs[:-1]),
                "unexpected archive cuts")
    require(len(jobs) == batch["jobs"] and records.sha(book) == pin["sha256"]["bounds"],
            "batch plan")
    total = batch["decisions"]

    def run(i, quota):
        path, exits = jobs[i]
        job = start(path)
        cls = job.path[0] // 2
        require(cls == archive if archive is not None else cls not in EARLY, "order mismatch")
        output = directory / f"trace-{i}"
        result = solver.run(job, quota, trace=output)
        require([child.path for child in result.children] == [start(e).path for e in exits],
                "wrong deferred paths")
        raw = output.read_bytes()
        output.unlink()
        return result.visits, pack("<5I", len(raw), result.visits, result.trials,
                                   len(result.boards), len(exits)) + raw

    # Ordinary jobs used a fixed quota. Archive intervals were cut from
    # one DFS, so only their last subtree may continue beyond the cut.
    cut = archive is not None and batch["exports"] > 0
    quota = 150_000 if archive is None else total
    with ThreadPoolExecutor(max_workers=workers) as pool:
        parts = list(pool.map(lambda i: run(i, quota), range(len(jobs) - int(cut))))
    if cut:
        remaining = total - sum(n for n, _ in parts)
        require(remaining > 0, "empty archive tail")
        parts.append(run(len(jobs) - 1, remaining))
    require(sum(n for n, _ in parts) == total, "decision count")

    payload = pack("<I", len(parts)) + b"".join(data for _, data in parts)
    rows, bounds, leaf = (directory / name for name in ("rows", "bounds", "leaf"))
    subprocess.run([translator, rows, bounds, leaf], input=payload, timeout=120, check=True)
    require(bounds.read_bytes() == book, "reconstructed boundary mismatch")
    require(records.sha(rows.read_bytes()) == pin["sha256"]["rows"]
            and rows.stat().st_size == pin["row_bytes"], "reconstructed row mismatch")
    terminal = archive is None and batch["first"] <= records.LEAF < batch["stop"]
    require(records.sha(leaf.read_bytes()) == records.TERMINAL if terminal else not leaf.stat().st_size,
            "complete board mismatch")
