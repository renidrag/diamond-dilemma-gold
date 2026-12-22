"""Recover both complete placements from the original search bytes, without a solver."""
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
import zlib

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parent / "verification/source/example"
TIP = "1e867ba5789aee2cb5e1e9f509ce21928bc1f06125071dad73061c89ee013921"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def frame(data):
    stream = zlib.decompressobj()
    raw = stream.decompress(data, 65 << 20)
    require(stream.eof and not stream.unused_data, "truncated or oversized frame")
    meta, tree = raw.split(b"\n", 1)
    return json.loads(meta), tree


def decode(meta, tree):
    """Walk a preorder of explicit moves. A full board is stored at a terminal."""
    root, counts, children, answers, peaks = meta
    words = (w for w, in struct.iter_unpack("<H", tree))
    path = [(next(words), next(words)) for _ in range(next(words))]
    first, pose = path[0]
    require(pose // 6 == 22 and first < 16, "opening")
    key = [6 * first + 2 * ((pose % 6) // 2)] + [p for _, p in path[1:]]
    require(key == root[0] and not answers, "unexpected job")
    found = []
    visits = attempts = exports = 0

    def walk(parent=0):
        nonlocal visits, attempts, exports
        visits += 1
        here = visits
        count, cell = divmod(next(words), 256)
        if cell == 255:
            require(count == 0, "expected a rejected terminal")
            board = [next(words) for _ in range(160)]
            require(all(board[x] == p for x, p in path), "decision mismatch")
            found.append((path.copy(), tuple(divmod(p, 6) for p in board), parent))
            return
        if count == 255:
            count = next(words)
        require(cell < 160 and len(path) < 160 and 0 < count <= 480, "menu")
        attempts += count
        for _ in range(count):
            kind, p = divmod(next(words), 1024)
            require(kind <= 7 and p < 960, "placement")
            if kind == 1:  # immediate child
                path.append((cell, p))
                walk(here)
                path.pop()
            elif kind == 7:  # deferred to a different job
                exports += 1

    walk()
    require(next(words, None) is None, "trailing words")
    require([visits, attempts, len(found)] == counts[:3] and exports == len(children), "counts")
    (path, board, parent), = found
    peak = peaks["placed"]
    partial = peak["literals"]
    require(peak["visit"] == parent and peak["decisions"] == len(path) - 1
            and len(partial) == 160 and sum(p >= 0 for p in partial) == peak["score"],
            "wrong predecessor")
    require(all(p < 0 or divmod(p, 6) == board[x] for x, p in enumerate(partial)), "partial")
    require(all(partial[x] == p for x, p in path[:-1]) and partial[path[-1][0]] < 0,
            "recorded decisions")
    return path, board, peak["score"]


def read_block():
    previous, report, following = map(json.loads, (HERE / "checkpoints.jsonl").read_bytes().splitlines())
    block = (HERE / "block-1305.bin").read_bytes()
    require(sha256(block).hexdigest() == report["tip"] == TIP, "block digest")
    require([r["blocks"] for r in (previous, report, following)] == [1304, 1305, 1306]
            and [r["checked"] for r in (previous, report, following)] == [0, 1, 1]
            and all(r["solutions"] == 0 for r in (previous, report, following))
            and previous["utc"] < report["utc"] < following["utc"]
            and report["utc"] == "2026-12-14T15:31:51.359+00:00", "checkpoint")
    header, body = block.split(b"\n", 1)
    h = json.loads(header)
    require(h["format"] == "gold-branches-1" and h["prev"] == previous["tip"] and h["index"] == report["blocks"]
            and h["first"] == previous["jobs"] and h["first"] + h["count"] == report["jobs"]
            and len(block) == report["bytes"] - previous["bytes"], "block chain")
    pos = 0
    totals = [0, 0, 0]
    jobs, matches = [], []
    for i in range(h["count"]):
        size, = struct.unpack_from("<I", body, pos)
        pos += 4
        meta, tree = frame(body[pos:pos + size])
        pos += size
        for j in range(3):
            totals[j] += meta[1][j]
        jobs.append((meta, tree))
        if meta[1][2]:
            matches.append(i)
    require(pos == len(body) and totals == [report[k] - previous[k]
            for k in ("visits", "attempts", "checked")], "checkpoint totals")
    index, = matches
    require(len({tuple(m[0][0]) for m, _ in jobs}) == len(jobs), "duplicate job")
    print(f"{report['utc']}  block {h['index']}, frame {index}, job {h['first'] + index}",
          file=sys.stderr if __name__ == "__main__" else sys.stdout)
    return jobs, index


def discovery():
    jobs, index = read_block()
    return decode(*jobs[index])


def schedule():
    data = (EXAMPLE / "frame.z").read_bytes()
    require(sha256(data).hexdigest() == json.loads((EXAMPLE / "frame.json").read_bytes())[-1],
            "verifier example")
    return decode(*frame(data))


if __name__ == "__main__":
    # The board is recovered solely from this directory. Format it like board.txt.
    sys.path.insert(0, str(HERE.parent))
    from solution.model import board_text
    _, placement, _ = discovery()
    sys.stdout.write(board_text(placement))
