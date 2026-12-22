"""Regenerate recorded batches, then check the fresh proofs with the frozen verifier."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from solution.model import require
from solver.solve import Solver
from verification import prepare
from verification.regenerate import generate


def options():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True, help="directory restored by prepare.py")
    p.add_argument("--work", type=Path, required=True, help="new, private working directory")
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--resume", action="store_true", help="trust previous local progress in --work")
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--batch", action="append", help="one batch name, repeat to select several")
    choice.add_argument("--all", action="store_true", help="regenerate and check all 48 openings (long)")
    args = p.parse_args()
    if not 1 <= args.workers <= min(256, os.cpu_count() or 1):
        p.error("invalid number of workers")
    return args


def verify_source(source):
    manifest = json.loads(prepare.checked(source / "release.json", prepare.RELEASE))
    for name, digest in manifest["files"].items():
        prepare.checked(source / name, digest)
    names = set()
    for f in source.rglob("*"):
        require(not f.is_symlink(), "unexpected link")
        if not f.is_dir():
            names.add(f.relative_to(source).as_posix())
    require(names == set(manifest["files"]) | {"release.json"}, "unexpected files in source")
    sys.path.insert(0, str(source))


def check_batch(session, solver, batch, book, pin):
    import engine
    import receipts
    import records
    import runner
    import storage

    start = monotonic()
    storage.free(session.work, 4 * storage.GIB)
    dest = session.scratch / str(session.seq)
    dest.mkdir(mode=0o700)
    name = batch["name"]
    print(f"{name} regenerating {batch['jobs']} searches", flush=True)
    generate(solver, records, batch, book, session.workers, dest,
             session.work / "build/schedule", pin)
    print(f"{name} rows match, generating proofs", flush=True)
    gen = runner.propose(session, dest)
    cert = dest / "proofs.cert"
    require(gen["n"] == batch["decisions"], "wrong number of proposals")
    stats = dict(records.counts(book), decisions=gen["n"])
    observed = dict(name=name, **stats, proof_bytes=cert.stat().st_size,
                    row_bytes=(dest / "rows").stat().st_size,
                    sha256=dict(rows=storage.digest(dest / "rows"), proofs=storage.digest(cert),
                                bounds=storage.digest(dest / "bounds")))
    require(observed == pin, "proof stream differs from the recorded summary")
    print(f"{name} proofs match, checking in compiled Lean", flush=True)
    linked, _ = session.check()
    engine.worker_report(session.header + linked, session.workers, stats,
                         receipts.expected(stats, gen["bytes"]))
    checked = (dest / "checked.bounds").read_bytes()
    require(checked == book == (dest / "bounds").read_bytes(), "checked paths differ")
    require(storage.digest(dest / "rows") == pin["sha256"]["rows"] and
            storage.digest(cert) == pin["sha256"]["proofs"], "changed during checking")
    for filename in ("rows", "leaf", "bounds", "proofs.cert", "checked.bounds"):
        (dest / filename).unlink()
    dest.rmdir()
    print(f"{name} accepted {stats['decisions']:,} decisions in {monotonic()-start:.1f}s",
          flush=True)
    return checked, observed


def replay(args):
    source = args.source.resolve()
    verify_source(source)
    # These modules belong to the exact same distribution that ran the original check.
    import build
    import plan
    import runner
    import storage

    require(storage.verify_release() == prepare.RELEASE, "changed release")
    layout = json.loads((source / "layout/batches.json").read_bytes())
    raw = (source / "layout/boundaries.bin").read_bytes()
    report = prepare.check_report(layout)
    prepare.check_links(layout, raw)
    pins = {b["name"]: b for b in report["batches"]}
    chosen = [b for b in layout["batches"] if args.all or b["name"] in args.batch]
    require(chosen and (args.all or len(chosen) == len(set(args.batch)) == len(args.batch)),
            "unknown or repeated batch")
    request = dict(report=prepare.REPORT, whole=args.all, names=[b["name"] for b in chosen])
    with storage.locked(args.work, None, create=not args.resume) as (work, fd):
        storage.free(work, 4 * storage.GIB)
        if args.resume:
            require(storage.read_json(work / "request.json") == request, "changed selection")
            print("Resuming with trusted local progress", flush=True)
        else:
            storage.save(work / "request.json", request)
        if not (work / "build").exists():
            build.build(work, prepare.RELEASE, args.workers, fd)
        build.verify(work, prepare.RELEASE)
        checked, results = [], []
        with TemporaryDirectory(dir=work) as tmp:
            solver = Solver(Path(tmp), "original")
            for i in range(0, len(chosen), 128):
                group = chosen[i:i + 128]
                books = [raw[b["offset"]:b["offset"]+b["length"]] for b in group]
                path = work / f"checked-{i}.bin"
                receipt = work / f"session-{i}.json"
                if not (receipt.exists() and args.resume):
                    # A session is provisional until Lean has cleanly signed off.
                    with TemporaryDirectory(dir=work) as scratch:
                        with runner.Session(work, Path(scratch), args.workers, len(group), fd) as s:
                            output = [check_batch(s, solver, b, book, pins[b["name"]])
                                      for b, book in zip(group, books, strict=True)]
                            s.finish()
                        require(not (Path(scratch) / "errors.log").stat().st_size, "checker errors")
                        storage.write(path, b"".join(record for record, _ in output))
                        storage.save(receipt, [stats for _, stats in output])
                results.extend(storage.read_json(receipt))
                checked.append(prepare.checked(path, sha256(b"".join(books)).hexdigest()))

        # Feed back only the paths returned by successful checker processes.
        build.verify(work, prepare.RELEASE)
        require(results == [pins[b["name"]] for b in chosen], "invalid session receipt")
        fresh = storage.fresh(work, "settlement")
        ledger = plan.settle(work / "build/checker", fresh / "final", b"".join(checked),
                             whole=args.all)
        decisions = sum(b["decisions"] for b in chosen)
        if args.all:
            summary = dict(version=1, release=prepare.RELEASE, scope="verify", batches=results,
                           ledger=ledger, decisions=decisions)
            require(summary == report, "incomplete verification")
            storage.save(work / "summary.json", summary)
            require(storage.digest(work / "summary.json") == prepare.REPORT, "summary mismatch")
            print(f"All 48 original openings verified, {decisions:,} decisions. No single loop.")
        else:
            print(f"Subset only, {decisions:,} decisions checked. No whole-puzzle conclusion.")
            print(f"External inputs {ledger['starts']:,}, outstanding outputs {ledger['owed']:,}.")
        storage.save(work / "result.json", dict(request=request, ledger=ledger,
                                               decisions=decisions, resumed=args.resume))


if __name__ == "__main__":
    replay(options())
