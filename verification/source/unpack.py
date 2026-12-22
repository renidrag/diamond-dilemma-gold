"""Restore only pinned regular records from the separate traversal downloads."""
import argparse
import json
import os
from pathlib import Path
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import records as r
from records import ROOT, require
import storage


def members(parts, manifest):
    """Verify each entire volume first, then enforce member metadata and hashes."""
    pins = {}
    sequence = None
    for i, part in enumerate(manifest["volumes"], 1):
        name = f"records-{i:02d}.tar"
        require(part["file"] == name, "unexpected volume name")
        src = parts/name
        require(src.stat().st_size == part["bytes"] and storage.digest(src) == part["sha256"],
                "changed or missing volume "+name)
        seen = 0
        with tarfile.open(src, "r:") as tar:
            for entry in tar:
                require(entry.type == tarfile.REGTYPE and not entry.pax_headers and
                        (entry.uid,entry.gid,entry.mtime,entry.uname,entry.gname,entry.linkname) ==
                        (0,0,0,"","","") and entry.mode == 0o644 and 0 < entry.size <= 200_000_000,
                        "unexpected volume metadata")
                if sequence is None:
                    require(entry.name == "schedule/frame-index.json", "missing frame index")
                    raw = tar.extractfile(entry).read()
                    require(r.sha(raw) == r.INDEX, "bad frame index")
                    pins = dict(r.input_pins(json.loads(raw)))
                    sequence = iter(pins)
                else:
                    raw = tar.extractfile(entry).read()
                require(entry.name == next(sequence, None) and len(raw) == entry.size
                        and r.sha(raw) == pins[entry.name], "wrong traversal record")
                seen += 1
                yield entry.name, raw
        require(seen == part["records"], "incorrect volume count")
    require(sequence is not None and next(sequence, None) is None and len(pins) == 923,
            "incomplete record collection")


def restore(parts, target, manifest):
    target.mkdir(mode=0o700)
    for name, data in members(parts, manifest):
        file = target/name
        file.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with file.open("xb") as out:
            out.write(data)
            out.flush()
            os.fsync(out.fileno())
    for name, expected in r.input_pins(r.read_index(target)):
        require(storage.digest(target/name) == expected, "restored file differs: "+name)
    print("Restored and checked 923 traversal records.")


if __name__ == "__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("downloads", type=Path)
    parser.add_argument("destination", type=Path, help="new directory, outside this release")
    a = parser.parse_args()
    storage.verify_release()
    require(storage.disjoint(ROOT, a.destination.resolve()), "choose a separate destination")
    storage.free(a.destination.resolve().parent, 7 * storage.GIB)
    restore(a.downloads, a.destination, storage.read_json(ROOT/"volumes.json"))
