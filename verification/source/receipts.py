"""Define campaign scope and check every durable receipt before reuse.

Receipts detect omissions, mix-ups and accidental corruption. The remedy
for an untrusted execution is to regenerate proofs and check them again.
"""
from dataclasses import asdict
import re
from tempfile import TemporaryDirectory
from pathlib import Path

import engine
import plan
import records as r
import storage
from plan import canonical
from records import ROOT, require, sha

# Fixed before timings. Include cut transfers, both sources, the first,
# middle and last ordinary batches, and the one two-loop terminal.
REHEARSAL = ("s0000", "s0853", "s1631", "s1706", "a19-00", "a19-01",
             "a00-00", "a00-01", "a01-25")
PER_SESSION = 128


class Target:
    def __init__(self, mode, data, selected=None):
        self.mode, self.data, self.selected = mode, data, selected
        self.whole = mode == "verify"
        require((mode == "replay") == (selected is not None), "select one batch only for replay")
        if mode == "example":
            book = (ROOT / "example/bounds").read_bytes()
            self.index = None
            self.batches = [r.Batch("example", r.LEAF, r.LEAF+1, 44_366)]
            self.books = {"example": book}
        else:
            require(data is not None, "recorded traversals are required")
            layout = plan.Plan.load(data, ROOT / "layout")
            self.index = layout.index
            if self.whole:
                self.batches = layout.batches
            elif mode == "rehearse":
                self.batches = layout.choose(REHEARSAL)
            elif mode == "replay":
                self.batches = layout.choose([selected])
            else:
                raise ValueError("unknown scope")
            self.books = {b.name:layout.books[b.name] for b in self.batches}
        self.raw = b"".join(self.books[b.name] for b in self.batches)
        self.incoming, self.owed = r.outstanding(self.raw)
        self.total = sum(b.decisions for b in self.batches)
        if self.whole:
            r.check_all(self.raw)
            require(self.total == r.DECISIONS, "wrong total")
        else:
            require(len(self.incoming) != 48 or self.owed, "incorrect sample scope")
        self.groups = [self.batches[i:i+PER_SESSION] for i in range(0, len(self.batches), PER_SESSION)]

    def identity(self, workers, release, build):
        return dict(version=1, mode=self.mode, selected=self.selected, workers=workers,
                    release=release, build=sha(canonical(build)), boundaries=sha(self.raw),
                    decisions=self.total, per_session=PER_SESSION,
                    batches=[b.name for b in self.batches])

    def check_inputs(self):
        if self.index is None:
            return
        # A bounded replay needs only the frames it actually uses. An
        # unrestricted run checks the whole pinned set on every restart.
        need = {"schedule/frame-index.json"}
        for batch in self.batches:
            if batch.archive is not None:
                need.add(f"archive/{batch.archive}.tree")
            else:
                for frame in self.index["frames"][batch.first:batch.stop]:
                    need.add(r.block(self.index, frame[3]))
        if self.whole:
            need.update(("schedule/opening.json", "schedule/frontier.json"))
            require(need == set(dict(r.input_pins(self.index))), "incomplete record dependency set")
        for name, pin in r.input_pins(self.index):
            if name in need:
                require(storage.digest(self.data / name) == pin, "changed input: "+name)


def expected(stats, size):
    return (f"linked cases={stats['jobs']} closed={stats['closed']} exported={stats['exports']} "
            f"decisions={stats['decisions']} bytes={size} missing=0 refused=0")


def public_batch(target, batch, receipt, workers, header):
    """Reconcile the checker with the original plan and the generator."""
    require(receipt["batch"] == asdict(batch), "receipt names another batch")
    hashes = receipt["sha256"]
    require(set(hashes) == {"bounds", "proofs", "rows"} and all(
        re.fullmatch("[0-9a-f]{64}", h) for h in hashes.values()), "file digest")
    book = target.books[batch.name]
    require(hashes["bounds"] == sha(book), "wrong checked boundary digest")
    stats = dict(r.counts(book), decisions=batch.decisions)
    gen = receipt["generated"]
    require(gen["n"] == batch.decisions, "generator decision count")
    engine.check_generation(gen, workers, receipt["proof_bytes"])
    transcript = header + receipt["linked"]
    report = engine.worker_report(transcript, workers, stats, expected(stats, gen["bytes"]))
    require(receipt["checked"] == report["linked"], "Lean timing or accounting mismatch")
    require(all(type(receipt[k]) is int and receipt[k] > 0 for k in
                ("row_bytes", "proof_bytes", "conversion_ns", "generation_ns", "wall_ns")),
            "invalid batch statistics")
    return dict(name=batch.name, **stats, sha256=hashes, proof_bytes=receipt["proof_bytes"],
                row_bytes=receipt["row_bytes"])


def read_session(folder, target, identity, serial, previous):
    storage.private_dir(folder)
    require({p.name for p in folder.iterdir()} == {"session.json", "boundaries.bin", "seal"},
            "unexpected files in committed session")
    rec = storage.read_json(folder / "session.json")
    seal = sha(canonical(rec))
    file = folder / "seal"
    require(file.is_file() and not file.is_symlink() and
            file.read_bytes() == (seal+"\n").encode(), "incorrect session seal")
    require((rec["run"], rec["serial"], rec["previous"]) ==
            (sha(canonical(identity)), serial, previous), "session chain or identity")
    expected_group = target.groups[serial]
    total = len(expected_group)
    require(rec["end"] == f"end {total}\n" and rec["exit"] == 0, "incomplete process exit")
    require(len(rec["batches"]) == total, "incomplete session")
    raw = r.checked(folder / "boundaries.bin", rec["boundaries"])
    require(raw == b"".join(target.books[b.name] for b in expected_group),
            "recorded boundaries disagree with plan")
    public = []
    for i, (b, item) in enumerate(zip(expected_group, rec["batches"], strict=True)):
        require(item["ack"] == f"checked {i}\n", "acknowledgement mismatch")
        public.append(public_batch(target, b, item, identity["workers"], rec["header"]))
    return seal, raw, public


def read_sessions(work, target, identity):
    """Only a complete, contiguous, hash-linked prefix can be resumed."""
    base = work / "sessions"
    storage.private_dir(base)
    folders = sorted(base.iterdir())
    require(len(folders) <= len(target.groups), "surplus sessions")
    previous, book, public = None, bytearray(), []
    for i, folder in enumerate(folders):
        require(folder.name == f"{i:05d}", "missing or unexpected session")
        previous, raw, output = read_session(folder, target, identity, i, previous)
        book.extend(raw)
        public.extend(output)
    require(not (work/"final").exists() or len(folders) == len(target.groups),
            "completed work has missing sessions")
    return len(folders), previous, bytes(book), public


def finalise(work, target, identity, *, review=False):
    n, tip, raw, public = read_sessions(work, target, identity)
    require(n == len(target.groups) and raw == target.raw, "unfinished traversal")
    require([b.name for b in target.batches] == [j["name"] for j in public] and
            sum(j["decisions"] for j in public) == target.total, "batch accounting")
    dest = work / "final"
    reviewing = review or dest.exists()
    if reviewing:
        with TemporaryDirectory(dir=work) as scratch:
            ledger = plan.settle(work / "build/checker", Path(scratch) / "paths",
                                 raw, whole=target.whole)
    else:
        audit = storage.fresh(work, "settlement")
        ledger = plan.settle(work / "build/checker", audit / "paths", raw, whole=target.whole)
    report = dict(version=1, scope=target.mode, release=identity["release"],
                  decisions=target.total, batches=public, ledger=ledger)
    if target.whole:
        require(ledger["starts"] == 48 and ledger["owed"] == 0 and
                ledger["jobs"] == 90_694 and ledger["exports"] == 90_646, "full ledger")
    checkpoint = dict(run=sha(canonical(identity)), sessions=n, tip=tip, public=sha(canonical(report)))
    if reviewing:
        storage.private_dir(dest)
        require(storage.read_json(dest / "checkpoint.json") == checkpoint and
                storage.read_json(dest / "summary.json") == report, "changed final record")
        storage.private_dir(dest/"paths")
        require(r.checked(dest/"paths/ledger.bin", ledger["digest"]) == raw, "changed final ledger")
        if not target.whole:
            for name, paths in (("in.bin", target.incoming), ("out.bin", target.owed)):
                wanted = b"".join(p + bytes(4) for p in paths)
                require(r.checked(dest/"paths"/name, sha(wanted)) == wanted, "changed sample boundary")
    else:
        storage.save(audit / "summary.json", report)
        storage.save(audit / "checkpoint.json", checkpoint)
        storage.move_new(audit, dest)
    print(f"{target.mode}: {len(public)} batches, {target.total:,} decisions. "
          f"Starts {ledger['starts']}, outstanding {ledger['owed']}.", flush=True)
    if not target.whole:
        print("Sample only. No credit towards the full campaign.", flush=True)
    return report
