"""Restore the exact offline verifier into a new directory. No network access."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tarfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
RELEASE = "635719353cf87d1a605e94fbd3fac26b9acebbf1b526c51f56dc6d17649d570d"
TABLES = "a360440966345d4817182be23c1851a7eda520afb1177a2eb6fd2f6b4d0b81d2"
REPORT = "ad58ca79752ba4551513050381a0f09d2450c717b41e0b9bbcce083d3c468c57"


def checked(path, digest):
    data = path.read_bytes()
    if path.is_symlink() or sha256(data).hexdigest() != digest:
        raise ValueError(f"Changed file: {path.name}")
    return data


def check_report(plan):
    """Check the recorded totals against the plan. This does not check proofs."""
    report = json.loads(checked(HERE / "summary.json", REPORT))
    if report["release"] != RELEASE or report["scope"] != "verify":
        raise ValueError("Wrong verification scope")
    totals = dict.fromkeys(plan["totals"], 0)
    for batch, run in zip(plan["batches"], report["batches"], strict=True):
        if batch["boundaries"] != run["sha256"]["bounds"] or batch["name"] != run["name"]:
            raise ValueError("Wrong batch or boundary")
        for k in totals:
            if batch[k] != run[k]:
                raise ValueError(f"Wrong {k} count in batch {run['name']}")
            totals[k] += run[k]
    decisions = totals.pop("decisions")
    ledger = dict(totals, starts=48, owed=0, digest=plan["boundaries"])
    if ledger != report["ledger"] or decisions != report["decisions"]:
        raise ValueError("Report and plan disagree")
    if plan["totals"] != dict(totals, decisions=decisions):
        raise ValueError("Wrong plan totals")
    return report


def check_links(plan, raw):
    """Validate the original handoffs and count each opening exactly once."""
    from verification.source import records
    records.check_all(raw)
    if records.sha(raw) != plan["boundaries"]:
        raise ValueError("Wrong ledger hash")
    at = 0
    archive = dict.fromkeys(records.HISTORICAL, 0)
    for b in plan["batches"]:
        book = raw[at:at+b["length"]]
        if b["offset"] != at or records.sha(book) != b["boundaries"]:
            raise ValueError("Invalid boundary offset")
        if any(b[k] != n for k, n in records.counts(book).items()):
            raise ValueError("Invalid job counts")
        if b["archive"] is not None:
            archive[b["archive"]] += b["decisions"]
        for start, _ in records.split_book(book):
            seat, pose = start[1], int.from_bytes(start[2:4], "little")
            cls = 3*seat + pose % 6 // 2
            if start[1:4] != records.opening(cls)[1:] or (
                    b["archive"] != (cls if cls in archive else None)):
                raise ValueError("Wrong opening")
        at += len(book)
    if at != len(raw) or archive != {k: n for k, (n, _) in records.TREES.items()}:
        raise ValueError("Incomplete ledger")
    n = plan["totals"]["decisions"]
    print(f"Report and ledger agree for {n:,} decisions, 36 + 12 openings, no missing transfers.")
    print("This checks accounting only. It does not replay the proofs.")


def prepare(dest=None):
    manifest = checked(SOURCE / "release.json", RELEASE)
    pins = json.loads(manifest)["files"]
    plan = json.loads(checked(SOURCE / "layout/batches.json", pins["layout/batches.json"]))
    check_report(plan)
    archive = HERE / "tables.tar.xz"
    checked(archive, TABLES)
    # All paths come from the pinned manifest. Never extract paths, links or
    # file attributes supplied by an archive. Refuse an existing directory.
    if dest is not None:
        dest.mkdir(mode=0o700, parents=True, exist_ok=False)
        (dest / "release.json").write_bytes(manifest)
    missing = set()
    for name, digest in pins.items():
        if dest is not None:
            (dest / name).parent.mkdir(exist_ok=True, parents=True)
        if name.startswith("physical/") or name == "layout/boundaries.bin":
            missing.add(name)
        else:
            data = checked(SOURCE / name, digest)
            if dest is not None:
                (dest / name).write_bytes(data)

    with tarfile.open(archive, "r|xz") as stream:
        for member in stream:
            name = member.name
            if name not in missing or not member.isfile() or not 0 < member.size < 80 << 20:
                raise ValueError("Unexpected table entry")
            missing.remove(name)
            data = stream.extractfile(member).read()
            if sha256(data).hexdigest() != pins[name]:
                raise ValueError(f"Changed table: {name}")
            if name == "layout/boundaries.bin":
                check_links(plan, data)
            if dest is not None:
                (dest / name).write_bytes(data)
    if missing:
        raise ValueError("Missing tables")
    if dest is not None:
        print(f"Restored {len(pins) + 1} files to {dest}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -IB verification/prepare.py NEW_DIRECTORY")
    sys.path.insert(0, str(HERE.parent))
    prepare(Path(sys.argv[1]))
