"""Construct the occupancy-only lookup tables, or restore the 2026 lookup for replay."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import tarfile

from solution.model import CORRECTED, ORIGINAL, TRIANGLES, catalogue, require, rotations

ROOT = Path(__file__).resolve().parents[1]
OLD = "2f425dfc683eec352a4565606c1854f5534dd3e1b0af1eac7db3519ae1c7952f"
NEW = "931d993b6df11c43f8101084d05983cb934c28fd9393ace8e570356eb1f47b91"
OCCUPANCY = "17ad576e50c902efd10aa6301be68e3689eec360fd6719d423736cb05a0c68d4"
HISTORICAL = "94a261c31f89aa3c5bded8f55853c5e5c51587e8e44d86b3934dcac9cb7afa6d"


def corner_input(words):
    """One bit per slot, then the three degrees for each of the 48 opening poses."""
    sides = [sum((d != "0") << k for k, d in enumerate(w[i:i + 11]))
             for w in words for i in (0, 11, 22)]
    incident = defaultdict(set)
    for x, tri in enumerate(TRIANGLES):
        for v in tri:
            incident[v].add(x)
    for x, tri in enumerate(TRIANGLES):
        rings = [incident[v] for v in tri]
        require(set.intersection(*rings) == {x}, "triangle")
        arms = [(rings[i] & rings[i - 1]) - {x} for i in range(3)]
        require(all(len(group) == 1 for group in arms), "neighbours")
        star = set.union(*arms) | {x}
        require(len(star) == 4, "star")
        gaps = [ring - star for ring in rings]
        require(all(len(g) == len(r) - 3 for g, r in zip(gaps, rings)), "corner size")
        require(len(set.union(*gaps)) == sum(map(len, gaps)), "overlapping corners")

    def degrees(x, k):
        return tuple(len(incident[TRIANGLES[x][(i + 1 - k) % 3]]) for i in range(3))

    positions = [degrees(x, k) for x in range(16) for k in range(3)]
    for mapping in rotations():
        for x, (y, shift) in enumerate(mapping[:16]):
            for k in range(3):
                require(degrees(y, (k - shift) % 3) == positions[3*x + k], "rotated degree")
    return (" ".join(map(str, sides + [n for pos in positions for n in pos])) + "\n").encode()


def make_tables(mode, build):
    source, digest = (ORIGINAL, OLD) if mode == "original" else (CORRECTED, NEW)
    require(sha256(source.read_bytes()).hexdigest() == digest, "unexpected catalogue")
    words = catalogue(source)
    table = build / "corners.bin"
    if mode == "original":
        # Extract a single pinned stream, without restoring any archive paths.
        with tarfile.open(ROOT / "verification/tables.tar.xz", "r|xz") as archive:
            entry = next(m for m in archive if m.name == "physical/archive.raw")
            require(entry.isfile() and entry.size == 5572021, "historical table format")
            data = archive.extractfile(entry).read()
        require(sha256(data).hexdigest() == HISTORICAL, "historical table digest")
        table.write_bytes(data)
    else:
        with table.open("xb") as out:
            subprocess.run([build / "corners"], input=corner_input(words), stdout=out,
                           check=True)
        require(sha256(table.read_bytes()).hexdigest() == OCCUPANCY, "corner table mismatch")
    return source, words, table
