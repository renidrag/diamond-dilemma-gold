"""Short CPU regression tests. No complete-puzzle search is started."""
from datetime import datetime, timezone
import json
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from solver.solve import DEMO, EDGE_DEMO, Job, Report, Solver, traverse
from solution.model import CORRECTED, catalogue, images, profile, read_board

REFERENCE = read_board(ROOT / "solution/board.txt")


class TestSearch(unittest.TestCase):
    def test_examples(self):
        for mode, visits, trials, depth, previous in (
            ("gold", 55475, 100164, 22, 66),
            ("original", 44366, 80718, 21, 73),
            ("edges", 3265, 5616, 23, 77),
        ):
            with self.subTest(mode=mode), TemporaryDirectory() as tmp:
                solver = Solver(Path(tmp), mode)
                task = Job(EDGE_DEMO if mode == "edges" else DEMO)
                result = solver.run(task, 150_000)
                self.assertFalse(result.children)
                self.assertEqual((result.visits, result.trials), (visits, trials))
                self.assertEqual(result.boards, [(depth, previous, REFERENCE)])
                output = Path(tmp) / "answers"
                output.mkdir()
                report = Report(solver, output, "example")
                report.receive(task, result.boards)
                if mode == "original":
                    self.assertFalse(list(output.iterdir()))
                    continue
                folder = output / "answer-1"
                info = json.loads((folder / "answer.json").read_text())
                self.assertEqual(info["mode"], mode)
                self.assertEqual(info["job_prefix"], list(task.path))
                self.assertEqual(datetime.fromisoformat(info["reported_utc"]).tzinfo, timezone.utc)
                self.assertEqual({read_board(p) for p in folder.glob("board-*.txt")},
                                 set(images(REFERENCE)))
                with self.assertRaisesRegex(ValueError, "symmetry duplicate"):
                    report.receive(task, result.boards)

    def test_save_before_next_job_and_stop(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            solver = Solver(folder, "edges")
            report = Report(solver, folder, "sample")
            run = solver.run
            first = Job(EDGE_DEMO)

            def observe(job, limit, trace):
                if job != first:
                    self.assertEqual(job.path, (2,))
                    self.assertEqual(read_board(folder / "answer-1/board-0.txt"), REFERENCE)
                    report.stop(signal.SIGTERM, None)
                return run(job, limit if job == first else 1, trace)

            with patch.object(solver, "run", observe):
                result = traverse(solver, [Job((0,)), Job((2,)), first], 1, 5000,
                                  sample=True, report=report)
            self.assertEqual(result[0], 3266)
            self.assertEqual(report.stopping, signal.SIGTERM)
            self.assertEqual(len(list((folder / "answer-1").glob("board-*.txt"))), 10)

            with patch("os.fsync", side_effect=OSError("write failed")), self.assertRaises(OSError):
                Report(solver, folder, "sample").receive(first, result[-1])
            self.assertFalse(list(folder.glob(".saving-*")))
            self.assertEqual(read_board(folder / "answer-1/board-0.txt"), REFERENCE)

    def test_cutting_a_subtree(self):
        # Force several handoffs. Replaying them in parallel must leave
        # exactly the same trace totals and board as one uncut search.
        with TemporaryDirectory() as tmp:
            solver = Solver(Path(tmp), "edges")
            task = Job(EDGE_DEMO)
            whole = solver.run(task, 150_000)
            first = solver.run(task, 512)
            self.assertTrue(first.children)
            split = traverse(solver, [task], 2, 512)
            self.assertEqual(split, (whole.visits, whole.trials, whole.fingerprint, whole.boards))
            child = first.children[0]
            with self.assertRaises(subprocess.CalledProcessError):
                solver.run(Job(child.path, child.key ^ 2), 512)
            with self.assertRaises(ValueError):
                traverse(solver, [task, task], 1, 1)

    def test_invalid_boards(self):
        words = catalogue(CORRECTED)
        t, r = REFERENCE[0]
        for bad in (REFERENCE[2], (t, r ^ 1), (t, (r + 2) % 6)):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                profile(words, (bad, *REFERENCE[1:]))


if __name__ == "__main__":
    unittest.main()
