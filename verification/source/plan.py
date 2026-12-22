"""Exact, deterministic job boundaries. A successful plan earns no proof credit."""
from dataclasses import asdict
import json
import subprocess

import records as r
from records import require, sha
from storage import canonical, write


def prepare(data, binary, dest):
    """Derive the expected ledger, without certificates or a puzzle solver."""
    index = r.read_index(data)
    original = list(r.journal_books(data, index))
    print(f"Reconstructed {len(original)} schedule80 jobs", flush=True)
    raw = bytearray()
    active = None
    for batch in r.batches(index):
        if batch.archive is None:
            raw.extend(b"".join(original[batch.first:batch.stop]))
        else:
            if active != batch.archive:
                active = batch.archive
                parts = r.tree_books(binary / "archive", data, active)
            raw.extend(parts[batch.first // r.LIMIT])
    plan = Plan(index, bytes(raw))
    dest.mkdir(mode=0o700)
    write(dest / "boundaries.bin", raw)
    write(dest / "batches.json", plan.summary)
    print("Structural check only", plan.totals, sha(raw), sha(plan.summary), flush=True)
    return plan


class Plan:
    """Derive the layout again from the pinned index and exact paths on each invocation."""

    def __init__(self, index, raw):
        r.check_all(raw)
        self.index = index
        self.batches = list(r.batches(index))
        # All roots are distinct. An interval's first incoming path may be deep.
        # For the archives, the per-batch root counts require the original cut census.
        spans = json.loads((r.ROOT / "intervals.json").read_bytes())
        items = iter(r.split_book(raw))
        self.books = {}
        self.metadata = {}
        at = 0
        totals = dict(jobs=0, closed=0, exports=0, decisions=0)
        for batch in self.batches:
            k = batch.archive
            if k is None:
                jobs = batch.stop - batch.first
            else:
                expected = spans[str(k)][batch.first // r.LIMIT]
                jobs = expected[1]
            end = at
            for j in range(jobs):
                root, out = next(items)
                cls = index["frames"][batch.first+j][2] if k is None else k
                require(root[1:4] == r.opening(cls)[1:], "wrong opening at boundary")
                end += len(root)+4+sum(map(len, out))
            book = raw[at:end]
            stats = dict(r.counts(book), decisions=batch.decisions)
            if k is not None:
                require([batch.decisions, jobs, stats["exports"], len(book)] ==
                        [*expected[:3], expected[4]], "archive cut census")
            self.books[batch.name] = book
            self.metadata[batch.name] = {**asdict(batch), **stats, "offset": at,
                                         "length": end-at, "boundaries": sha(book)}
            for name in totals:
                totals[name] += stats[name]
            at = end
        require(at == len(raw) and next(items, None) is None, "surplus boundaries")
        require(len(self.batches) == len(self.books) == 1979 and
                sum(b.archive is not None for b in self.batches) == 272 and
                sum(b.terminal for b in self.batches) == 1 and
                (totals["jobs"], totals["exports"], totals["decisions"]) ==
                (90_694, 90_646, r.DECISIONS), "incorrect campaign totals")
        self.totals = totals
        self.summary = canonical(dict(batches=list(self.metadata.values()), totals=totals,
                                      boundaries=sha(raw), version=1))

    @classmethod
    def load(cls, data, directory):
        result = cls(r.read_index(data), (directory / "boundaries.bin").read_bytes())
        require(result.summary == (directory / "batches.json").read_bytes(), "changed batch plan")
        return result

    def choose(self, names):
        require(len(names) == len(set(names)) and names and all(n in self.books for n in names),
                "unknown or repeated batch")
        table = {b.name: b for b in self.batches}
        return [table[n] for n in names]


def settle(exe, directory, raw, *, whole):
    """Check the exact multisets again in compiled Lean, with independent roots for full scope."""
    directory.mkdir(mode=0o700)
    book = directory / "ledger.bin"
    write(book, raw)
    starts, owed = r.outstanding(raw)
    stats = r.counts(raw)
    if whole:
        r.check_all(raw)
        args = [exe, "links", book]
    else:
        ins, outs = directory / "in.bin", directory / "out.bin"
        for file, paths in ((ins, starts), (outs, owed)):
            write(file, b"".join(p + bytes(4) for p in paths))
        args = [exe, "subset", book, ins, outs]
    response = subprocess.check_output(args, timeout=180, text=True)
    want = (f"ledger jobs={stats['jobs']} exports={stats['exports']} "
            f"starts={len(starts)} owed={len(owed)}\n")
    require(response == want and book.read_bytes() == raw, "ledger disagreement")
    return dict(**stats, starts=len(starts), owed=len(owed), digest=sha(raw))
