"""Check the Gold single-loop traversal offline, or run a smaller demonstration."""
import argparse
from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import resource
import sys

# Run with -IB to avoid user startup packages and bytecode in the release.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
import plan
import receipts
from records import ROOT, require
import runner
import storage


def inspect(work):
    """Operational progress only. Validate the checkpoint separately before trusting it."""
    storage.private_dir(work)
    with (work / ".lock").open("rb") as fd:
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            print("The work directory is locked by a running process.")
        else:
            print("No active writer.")
    if not (work / "run.json").exists():
        print("No run checkpoint yet. Check setup and build output.")
        return
    identity = storage.read_json(work / "run.json")
    folders = sorted((work / "sessions").iterdir())
    decisions = 0
    for folder in folders:
        session = storage.read_json(folder / "session.json")
        decisions += sum(v["batch"]["decisions"] for v in session["batches"])
    print(f"Scope {identity['mode']}. Recorded {decisions:,} of {identity['decisions']:,} "
          f"decisions in {len(folders)} sessions. Progress only.")
    if (work/"progress.json").exists():
        latest = storage.read_json(work/"progress.json")
        stamp = datetime.fromtimestamp(latest.pop("updated_unix_ns") / 1e9, timezone.utc)
        print(stamp.isoformat(timespec="seconds"), json.dumps(latest, sort_keys=True))


def initialise(work, fd, release, workers):
    result = build.build(work, release, workers, fd)
    require(result == build.verify(work, release), "build readback")
    return result


def preflight(work, binary, data):
    derived = plan.prepare(data, binary, work / "derived")
    for name in ("batches.json", "boundaries.bin"):
        require((work/"derived"/name).read_bytes() == (ROOT/"layout"/name).read_bytes(),
                "regeneration changed the campaign plan")
    book = (work/"derived/boundaries.bin").read_bytes()
    report = plan.settle(binary/"checker", work/"structural", book, whole=True)
    require(report["jobs"] == derived.totals["jobs"], "structural job count")
    print(f"Plan only. All {report['starts']} opening paths accounted for. "
          "No proof generation or campaign credit.")


def main():
    os.umask(0o077)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["example", "plan", "rehearse", "replay", "verify", "status"])
    parser.add_argument("--work", type=Path, required=True, help="new private output directory")
    parser.add_argument("--records", type=Path, help="directory containing schedule/ and archive/")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--batch", help="one batch identifier for replay")
    parser.add_argument("--all-48", action="store_true", help="required only for the full verification")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--resume", action="store_true", help="use complete sessions in this workspace")
    action.add_argument("--review", action="store_true", help="audit receipts, without generating proofs")
    a = parser.parse_args()
    if a.mode == "status":
        inspect(a.work)
        return
    if not 1 <= a.workers <= (os.cpu_count() or 1):
        parser.error("choose a worker count within available logical CPUs")
    if (a.mode == "verify") != a.all_48:
        parser.error("only verify uses --all-48, and always requires it")
    if a.mode == "plan" and (a.resume or a.review):
        parser.error("a structural plan needs its own new directory")
    if (a.mode == "replay") != bool(a.batch):
        parser.error("use --batch only for replay")
    if (a.mode == "example") != (a.records is None):
        parser.error("--records is required except for the embedded example")
    data = a.records.resolve(strict=True) if a.records else None
    release = storage.verify_release()
    print("Pinned release", release, flush=True)
    if a.mode == "verify":
        require(not storage.read_json(ROOT / "release.json")["development"], "development build")
    fresh = not (a.resume or a.review)
    with storage.locked(a.work, data, create=fresh) as (work, fd):
        if a.mode == "plan":
            initialise(work, fd, release, a.workers)
            preflight(work, work/"build", data)
            return
        target = receipts.Target(a.mode, data, a.batch)
        if not a.review:
            storage.free(work, runner.minimum(target))
        target.check_inputs()
        if fresh:
            info = initialise(work, fd, release, a.workers)
            if target.mode in ("rehearse", "verify"):
                raw = (ROOT/"layout/boundaries.bin").read_bytes()
                dry = plan.settle(work/"build/checker", work/"predicted", raw, whole=True)
                print(f"Predicted ledger only. {dry['jobs']} jobs across {dry['starts']} starts. "
                      "No proof credit.", flush=True)
            (work/"sessions").mkdir(mode=0o700)
        else:
            info = build.verify(work, release)
        identity = target.identity(a.workers, release, info)
        if fresh:
            storage.save(work / "run.json", identity)
        require(storage.read_json(work/"run.json") == identity, "wrong run, worker count or build")
        runner.run(work, target, identity, fd, review=a.review)


if __name__ == "__main__":
    main()
