"""Fast checks. Run after the example with python3 -IB test_release.py EXAMPLE_WORK."""
from copy import deepcopy
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
import plan
import receipts
import records as r
import storage as store

REFERENCE = "4d5298cb1d83ea2e6f40588de28742dbd0727e8deb6f7823702fba08aaceb840"


class ReleaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.target = receipts.Target("example", None)
        cls.identity = store.read_json(WORK/"run.json")
        release = store.verify_release()
        cls.binary = WORK/"build"
        compiled = build.verify(WORK, release)
        if cls.target.identity(cls.identity["workers"], release, compiled) != cls.identity:
            raise ValueError("use an example from this release")
        cls.book = cls.target.raw
        cls.ledger = (r.ROOT/"layout/boundaries.bin").read_bytes()
        cls.record = store.read_json(WORK/"sessions/00000/session.json")
        cls.first = cls.record["batches"][0]

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()

    def test_known_proof(self):
        count, _, raw, report = receipts.read_sessions(WORK, self.target, self.identity)
        self.assertEqual((count, raw), (1, self.book))
        self.assertEqual(report[0]["sha256"]["proofs"], REFERENCE)
        self.assertEqual(report[0]["decisions"], 44_366)
        self.assertEqual(store.read_json(WORK/"final/summary.json")["batches"], report)

    def test_reconstruct_example(self):
        r.translate(self.binary, None, None, self.target.batches[0], self.tmp)
        self.assertEqual(store.digest(self.tmp/"rows"), self.first["sha256"]["rows"])
        self.assertEqual((self.tmp/"bounds").read_bytes(), self.book)
        self.assertEqual(store.digest(self.tmp/"leaf"), r.TERMINAL)

    def test_worker_accounting(self):
        header = self.record["header"]
        def change_count(d):
            d["generated"]["workers"][0]["n"] += 1
        def change_bytes(d):
            d["proof_bytes"] -= 1
        def suppress_check(d):
            d["linked"] = d["linked"].replace("missing=0","missing=1")
        def change_blocks(d):
            d["linked"] = d["linked"].split("blocks=")[0]+"blocks=0 active=1\n"
        for update in (change_count, change_bytes, suppress_check, change_blocks):
            with self.subTest(update=update.__name__):
                changed = deepcopy(self.first)
                update(changed)
                with self.assertRaises(ValueError):
                    receipts.public_batch(self.target, self.target.batches[0], changed,
                                          self.identity["workers"], header)

    def test_malformed_checkpoint(self):
        folder = self.tmp / "00000"
        shutil.copytree(WORK/"sessions/00000", folder)
        def read():
            receipts.read_session(folder, self.target, self.identity, 0, None)
        for field, value in (("previous","1"*64), ("serial",1), ("batches",[]),
                             ("exit",1), ("end",""), ("run","0"*64)):
            with self.subTest(field=field):
                obj = {**self.record, field:value}
                store.save(folder/"session.json", obj)
                store.write(folder/"seal", (r.sha(plan.canonical(obj))+"\n").encode())
                with self.assertRaises(ValueError):
                    read()
        store.save(folder/"session.json", self.record)
        with self.assertRaises(ValueError):
            read()
        shutil.copyfile(WORK/"sessions/00000/seal", folder/"seal")
        read()
        (folder/"boundaries.bin").write_bytes(self.book[:-1])
        with self.assertRaises(ValueError):
            read()

    def test_lean_ledger(self):
        book = self.tmp/"ledger"
        def check(raw, ok):
            book.write_bytes(raw)
            p = subprocess.run([self.binary/"checker", "links", book], timeout=120,
                               capture_output=True, env=build.environment(1))
            if ok:
                self.assertEqual(p.returncode, 0, p.stderr)
                self.assertEqual(p.stdout, b"ledger jobs=90694 exports=90646 starts=48 owed=0\n")
            else:
                self.assertGreater(p.returncode, 0)
                self.assertFalse(p.stdout)
        check(self.ledger, True)
        check(self.book, False)
        check(self.ledger[:-1], False)
        check(self.ledger+self.book, False)
        x = r.opening(0)
        check(self.ledger+x+b"\x01\x00\x00\x00"+x, False)

    def test_archive_decoder(self):
        # Root plus two children. The parent exports across two windows.
        raw = bytes([1, 1, 0, 0, 2, 2, 1, 0, 2, 2, 7, 0])
        args = [self.binary/"archive", "0", "1", "3", "0", self.tmp/"rows"]
        data = subprocess.check_output(args, input=raw, timeout=10)
        books = []
        while data:
            n = int.from_bytes(data[:4], "little")
            self.assertGreater(n, 0)
            books.append(data[4:4+n])
            data = data[4+n:]
        self.assertEqual([r.counts(b)["exports"] for b in books], [2,0,0])
        self.assertEqual(r.outstanding(b"".join(books)), ([r.opening(0)], []))
        self.assertEqual((self.tmp/"rows").read_bytes(), r.opening(0)+bytes([1,2,0,1,0,7,0]))
        for broken in (raw[:-1], raw+b"X", raw[:8]+raw[4:8], raw[:4]+b"\x03"+raw[5:]):
            p = subprocess.run(args, input=broken, capture_output=True, timeout=10)
            self.assertGreater(p.returncode, 0)

    def test_lock_and_space(self):
        work = self.tmp/"test"
        with store.locked(work, None, create=True):
            with self.assertRaises(BlockingIOError):
                with store.locked(work, None, create=False):
                    self.fail("second writer allowed")
            with patch("storage.shutil.disk_usage") as usage:
                usage.return_value.free = 1
                with self.assertRaises(ValueError):
                    store.free(work, 2)
        with self.assertRaises(ValueError):
            with store.locked(work/"child", work, create=True):
                self.fail("scratch in recorded data")

    def test_no_implicit_full_run(self):
        p = subprocess.run([sys.executable, "-IB", r.ROOT/"check.py", "verify",
                            "--work", self.tmp/"never"], capture_output=True, timeout=10)
        self.assertEqual(p.returncode, 2)
        self.assertIn(b"--all-48", p.stderr)
        self.assertFalse((self.tmp/"never").exists())


if __name__ == "__main__":
    os.umask(0o077)
    if len(sys.argv) != 2:
        raise SystemExit("supply one example directory")
    WORK = Path(sys.argv.pop()).resolve()
    unittest.main()
