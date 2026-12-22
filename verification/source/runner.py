"""Bounded certificate generation and one audited Lean process per session."""
from contextlib import contextmanager
from dataclasses import asdict
import json
import os
import resource
import signal
import subprocess
from time import monotonic_ns, time_ns

import build
import engine
import receipts
from plan import canonical
import records as r
from records import ROOT, require, sha
import storage as store

CATALOGUE = ROOT / "physical/archive.raw"
LAYERS = ROOT / "physical/layers"
MAX_PROOF = 2 * store.GIB


def progress(work, stage, **extra):
    obj = dict(stage=stage, updated_unix_ns=time_ns(), **extra)
    store.save(work / "progress.json", obj)
    print(canonical(obj).decode().strip(), flush=True)


def cap_output():
    # Runs in the producer child only. A full filesystem or an excessive
    # certificate is an error, never a reason to accept a shorter stream.
    soft, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
    limit = min(soft, MAX_PROOF) if soft != resource.RLIM_INFINITY else MAX_PROOF
    resource.setrlimit(resource.RLIMIT_FSIZE, (limit, hard))


def minimum(target):
    return (20 if target.whole else 4) * store.GIB


@contextmanager
def deadline(seconds):
    def expired(*_):
        raise TimeoutError("no timely response from the Lean checker")
    saved = signal.signal(signal.SIGALRM, expired)
    try:
        signal.alarm(seconds)
        yield
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, saved)


class Session:
    """Line-oriented protocol. Lean chooses and checks the next sequence number."""

    def __init__(self, work, scratch, workers, total, fd):
        self.work, self.scratch, self.workers = work, scratch, workers
        self.total, self.fd = total, fd
        self.env = build.environment(workers)
        self.seq = 0

    def __enter__(self):
        self.log = (self.scratch / "errors.log").open("xb")
        args = [self.work/"build/checker", "session", self.scratch, CATALOGUE, LAYERS,
                str(self.total)]
        try:
            self.proc = subprocess.Popen(args, cwd=ROOT, env=self.env, stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, stderr=self.log,
                                         pass_fds=(self.fd,))
            self.header = self.line()+self.line()
            require(self.header.startswith("static audit passed layers=6 rotations=10\nsetup_ns=")
                    and self.header.endswith(f" workers={self.workers}\n"), "missing physical audit")
            print(self.header.rstrip(), flush=True)
            return self
        except BaseException:
            self.close()
            raise

    def line(self):
        with deadline(1800):
            line = self.proc.stdout.readline(1024)
        require(line.endswith(b"\n"), "checker stopped or sent an incomplete line")
        return line.decode("ascii")

    def check(self):
        i = self.seq
        self.proc.stdin.write(f"batch {i}\n".encode())
        self.proc.stdin.flush()
        linked, ack = self.line(), self.line()
        require(ack == f"checked {i}\n", "checker reply out of sequence")
        self.seq += 1
        return linked, ack

    def finish(self):
        require(self.seq == self.total, "short session")
        self.proc.stdin.write(b"end\n")
        self.proc.stdin.close()
        last = self.line()
        require(last == f"end {self.total}\n", "missing session end")
        require(self.proc.wait(timeout=120) == 0 and self.proc.stdout.read(1) == b"",
                "unexpected checker exit or trailing reply")
        return last

    def close(self):
        if hasattr(self, "proc"):
            if self.proc.poll() is None:
                self.proc.terminate()
                try:
                    self.proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self.proc.kill()
                    self.proc.wait()
            self.proc.stdout.close()
            self.proc.stdin.close()
        self.log.close()

    def __exit__(self, *_):
        self.close()


def propose(session, dest):
    cert = dest / "proofs.cert"
    temp = dest / "partial.cert"
    args = [session.work/"build/producer", CATALOGUE, dest/"rows", temp, str(session.workers)]
    run = subprocess.run(args, cwd=ROOT, env=session.env, check=True, stdout=subprocess.PIPE,
                         stderr=session.log, timeout=3600, preexec_fn=cap_output,
                         pass_fds=(session.fd,))
    details = json.loads(run.stdout)
    engine.check_generation(details, session.workers, temp.stat().st_size)
    store.move_new(temp, cert)
    return details


def process(session, target, batch, ordinal):
    """The only transient large files are in this one fresh, numbered directory."""
    work = session.work
    start = monotonic_ns()
    dest = session.scratch / str(session.seq)
    dest.mkdir(mode=0o700)
    floor = minimum(target)
    amount = store.free(work, floor)
    progress(work, "convert", batch=batch.name, ordinal=ordinal, free=amount)
    r.translate(work/"build", target.data, target.index, batch, dest)
    expected_book = target.books[batch.name]
    require((dest/"bounds").read_bytes() == expected_book, "sender and recipient paths disagree")
    stats = dict(r.counts(expected_book), decisions=batch.decisions)
    rh = store.digest(dest/"rows")
    size = (dest/"rows").stat().st_size
    require(0 < size <= 1 << 30, "invalid decision stream size")
    before = store.free(work, floor)
    progress(work, "generate", batch=batch.name, ordinal=ordinal, rows=size, free=before)
    launched = monotonic_ns()
    gen = propose(session, dest)
    generated = monotonic_ns()
    require(gen["n"] == batch.decisions, "wrong number of proposed proofs")
    cert = dest / "proofs.cert"
    cb = cert.stat().st_size
    ph = store.digest(cert)
    progress(work, "check", batch=batch.name, ordinal=ordinal, proofs=cb,
             free=store.free(work, floor-MAX_PROOF))
    linked, ack = session.check()
    response = engine.worker_report(session.header+linked, session.workers, stats,
                                    receipts.expected(stats, gen["bytes"]))
    checked = (dest/"checked.bounds").read_bytes()
    require(checked == expected_book == (dest/"bounds").read_bytes(),
            "checked boundaries disagree with the plan")
    require(store.digest(cert) == ph and store.digest(dest/"rows") == rh, "changed during replay")
    record = dict(batch=asdict(batch), generated=gen, linked=linked, ack=ack,
                  checked=response["linked"], proof_bytes=cb, row_bytes=size,
                  sha256=dict(rows=rh, proofs=ph, bounds=sha(checked)),
                  conversion_ns=launched-start, generation_ns=generated-launched,
                  wall_ns=monotonic_ns()-start)
    receipts.public_batch(target, batch, record, session.workers, session.header)
    # Persist the bytes echoed by the checker and the per-job accounting
    # before removing reproducible data. These records remain provisional
    # until the process has exited and the whole session is committed.
    store.write(dest/"checked.bounds", checked)
    store.save(dest/"batch.json", record)
    require(store.read_json(dest/"batch.json") == record and
            (dest/"checked.bounds").read_bytes() == checked, "failed provisional readback")
    if target.mode in ("verify", "rehearse"):
        for f in ("rows", "bounds", "proofs.cert", "leaf"):
            (dest/f).unlink(missing_ok=True)
        store.sync_dir(dest)
    progress(work, "checked", batch=batch.name, ordinal=ordinal, decisions=batch.decisions,
             elapsed_ns=monotonic_ns()-start, temporary_bytes=cb+size)
    return record, checked


def commit_session(work, target, identity, fd, serial, previous):
    group = target.groups[serial]
    scratch = store.fresh(work, "attempt")
    start = monotonic_ns()
    progress(work, "audit", session=serial, batches=len(group), attempt=scratch.name)
    results, paths = [], bytearray()
    with Session(work, scratch, identity["workers"], len(group), fd) as verifier:
        for batch in group:
            item, checked = process(verifier, target, batch, serial*receipts.PER_SESSION+len(results))
            results.append(item)
            paths.extend(checked)
        end = verifier.finish()
    require((scratch/"errors.log").stat().st_size == 0, "diagnostics from producer or checker")
    frozen = build.verify(work, identity["release"])
    require(identity == target.identity(identity["workers"], store.verify_release(), frozen),
            "release, executable or run identity changed")
    record = dict(run=sha(canonical(identity)), serial=serial, previous=previous,
                  header=verifier.header, end=end, exit=0, batches=results,
                  boundaries=sha(paths), elapsed_ns=monotonic_ns()-start)
    ready = scratch / "ready"
    ready.mkdir(mode=0o700)
    store.write(ready / "boundaries.bin", paths)
    store.save(ready / "session.json", record)
    store.write(ready / "seal", (sha(canonical(record))+"\n").encode())
    tip, _, _ = receipts.read_session(ready, target, identity, serial, previous)
    store.move_new(ready, work / "sessions" / f"{serial:05d}")
    return tip


def run(work, target, identity, fd, *, review=False):
    require(store.read_json(work / "run.json") == identity, "workspace identity mismatch")
    count, tip, _, public = receipts.read_sessions(work, target, identity)
    if review or (work/"final").exists():
        return receipts.finalise(work, target, identity, review=True)
    committed = sum(b["decisions"] for b in public)
    print(f"Committed {count} of {len(target.groups)} sessions. Durable decisions {committed:,} of {target.total:,}.",
          flush=True)
    start = monotonic_ns()
    initial = committed
    for i in range(count, len(target.groups)):
        if (work / "STOP").exists():
            progress(work, "paused", sessions=i, durable=committed)
            return None
        tip = commit_session(work, target, identity, fd, i, tip)
        committed += sum(b.decisions for b in target.groups[i])
        elapsed = (monotonic_ns()-start)/1e9
        eta = (target.total-committed)*elapsed/(committed-initial)
        progress(work, "committed", sessions=i+1, durable=committed, total=target.total,
                 estimated_seconds=round(eta), free=store.free(work, minimum(target)))
    # A changed or lost original must be discovered before issuing a conclusion.
    target.check_inputs()
    require(store.read_json(work/"run.json") == identity, "run changed")
    result = receipts.finalise(work, target, identity)
    progress(work, "complete", scope=target.mode, durable=target.total, sessions=len(target.groups))
    return result
