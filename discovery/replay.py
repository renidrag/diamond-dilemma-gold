"""Repeat the discovery job, or the entire block containing it."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from discovery.record import decode, read_block
from solution.model import CORRECTED, ORIGINAL, catalogue, profile, read_board, require
from solver.solve import DEMO, Job, Solver


def compare(meta, saved, result, fresh):
    root, stats, exits, answers, _ = meta
    require(root[1] == result.initial and not answers, "wrong starting state or unexpected answer")
    require([result.visits, result.trials, len(result.boards), result.fingerprint] == stats,
            "job totals")
    require(exits == [[list(j.path), j.key] for j in result.children], "deferred subtrees")
    require(fresh == saved, "recorded and reconstructed decisions differ")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--block", action="store_true", help="also repeat the 284 surrounding jobs")
    p.add_argument("--workers", type=int, default=1, help="concurrent jobs with --block")
    args = p.parse_args()
    if not 1 <= args.workers <= (os.cpu_count() or 1):
        p.error("invalid worker count")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        solver = Solver(folder, "discovery")

        def run(name, prefix):
            # Every job had the same visit cap. Only its explicit choices go into the search.
            trace = folder / name
            result = solver.run(Job(tuple(prefix)), 150_000, trace=trace)
            fresh = trace.read_bytes()
            trace.unlink()
            return result, fresh

        # Compute this job before even opening the record or the published board.
        print(f"Repeating the original job from {len(DEMO)} choices. Quota 150,000.", flush=True)
        result, fresh = run("discovery", DEMO)
        jobs, index = read_block()
        meta, saved = jobs[index]
        require(meta[0][0] == list(DEMO), "starting choices")
        compare(meta, saved, result, fresh)
        path, board, before = decode(meta, saved)
        require(result.boards == [(len(path), before, board)], "terminal")
        require(board == read_board(ROOT / "solution/board.txt"), "placement")
        require(profile(catalogue(ORIGINAL), board) == [(14, 9), (351, 157)]
                and profile(catalogue(CORRECTED), board) == [(365, 160)], "circuits")
        print(f"Match. {result.visits:,} visits, {result.trials:,} trials, {len(saved):,} trace bytes.")
        print(f"{len(path)} explicit choices. Last choice took {before} pieces to 160.")
        print(f"One complete board with two loops. This job deferred {len(result.children)} other subtrees.")

        if args.block:
            def other(i):
                m, tree = jobs[i]
                compare(m, tree, *run(str(i), m[0][0]))

            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                for _ in pool.map(other, (i for i in range(len(jobs)) if i != index)):
                    pass
            size = sum(len(t) for _, t in jobs)
            print(f"All {len(jobs)} jobs matched, {size:,} trace bytes in total. One block only.")


if __name__ == "__main__":
    main()
