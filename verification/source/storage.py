"""Durable local records and an exclusive writer. No remote storage or network."""
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import shutil
import stat
from tempfile import NamedTemporaryFile
from uuid import uuid4

from records import ROOT, require, sha

GIB = 1 << 30


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)+"\n").encode()


def digest(path):
    from hashlib import sha256
    require(path.is_file() and not path.is_symlink(), f"expected plain file: {path.name}")
    h = sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def read_json(path):
    require(path.is_file() and not path.is_symlink(), f"missing record: {path.name}")
    raw = path.read_bytes()
    obj = json.loads(raw)
    require(raw == canonical(obj), f"noncanonical record: {path.name}")
    return obj


def sync_dir(directory):
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write(path, raw):
    """Replace within the same filesystem, syncing both file and directory."""
    require(not path.is_symlink(), "refusing symlink")
    with NamedTemporaryFile(dir=path.parent, delete=False, prefix=".writing-") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)
    sync_dir(path.parent)


def save(path, obj):
    write(path, canonical(obj))


def move_new(source, dest):
    require(not dest.exists() and not dest.is_symlink(), f"destination exists: {dest.name}")
    os.rename(source, dest)
    sync_dir(dest.parent)
    if source.parent != dest.parent:
        sync_dir(source.parent)


def verify_release():
    manifest = read_json(ROOT / "release.json")
    require(manifest["version"] == 1 and manifest["name"] == "gold-single-loop-cpu-n",
            "unknown release")
    actual = set()
    for f in ROOT.rglob("*"):
        require(not f.is_symlink(), "links are not release members")
        if not f.is_dir():
            require(f.is_file(), "unexpected file type")
            actual.add(f.relative_to(ROOT).as_posix())
    require(actual == {"release.json"} | set(manifest["files"]), "missing or extra release files")
    for name, pin in manifest["files"].items():
        require(digest(ROOT / name) == pin, "release change in "+name)
    return sha(canonical(manifest))


def disjoint(a, b):
    return a != b and a not in b.parents and b not in a.parents


def private_dir(path):
    st = path.lstat()
    require(stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and not st.st_mode & 0o077,
            f"need a private owned directory: {path.name}")


def free(work, reserve):
    amount = shutil.disk_usage(work).free
    require(amount >= reserve, f"low disk space, require {reserve/GIB:.1f} GiB free")
    return amount


@contextmanager
def locked(work, records, *, create):
    require(not work.is_symlink(), "workspace must not be a link")
    work = work.resolve()
    require(disjoint(work, ROOT) and (records is None or disjoint(work, records.resolve())),
            "workspace must be separate from source and records")
    if create:
        work.mkdir(mode=0o700, parents=False, exist_ok=False)
    private_dir(work)
    fd = os.open(work / ".lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield work, fd
    finally:
        # A verifier or producer inherited this descriptor. Never unlock
        # on behalf of a child still finishing after loss of the parent.
        os.close(fd)


def fresh(work, prefix):
    folder = work / (prefix+"-"+uuid4().hex)
    folder.mkdir(mode=0o700)
    return folder
