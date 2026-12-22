"""Pinned input streams. Batch boundaries never depend on solver timing or hardware."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import zlib

LIMIT = 917_504
LEAF = 82_385  # Zero-based frame containing the single complete board.
ORDINARY = 1_473_667_189
ARCHIVED = 244_949_006
DECISIONS = ORDINARY + 1 + ARCHIVED
HISTORICAL = frozenset(range(6)) | frozenset(range(15, 21))
CLASSES = frozenset(range(48)) - HISTORICAL
ROOT = Path(__file__).resolve().parent
INDEX = "56b1c4b0d36dcf7e9a4010880dc382ca694162e8beb52f3b7c7a0386fa99005c"
ORIGIN = "1517bbf7507db0999ce0ac89303abb4f8298b1a5a47d8c5d732edd24d9fe1ebe"
FINAL = "862fa238a1f2483d197b78673ddd8cb0d89d04d7f38fc5a714443d645179634b"
TERMINAL = "0b9cf46bea36bd3da27c7b8f392a93f28afe8f0cb59bc899a8983582bf01413c"
TREES = {int(k): v for k, v in json.loads((ROOT / "trees.json").read_bytes()).items()}


def require(passed, why):
    if not passed:
        raise ValueError(why)


def sha(data):
    return sha256(data).hexdigest()


def checked(file, expected):
    require(file.is_file() and not file.is_symlink(), f"not a plain file: {file.name}")
    raw = file.read_bytes()
    require(sha(raw) == expected, f"changed file: {file.name}")
    return raw


def hand(x):
    i = x % 16
    start = 0 if i < 7 else 7 if i < 12 else 12 if i < 15 else 15
    return (x // 80 + i - start) % 2


def opening(k):
    require(0 <= k < 48, "invalid class")
    x = k // 3
    return struct.pack("<BBH", 1, x, 132 + 2*(k % 3) + hand(x))


def path_matches(parent, child):
    return child[0] > parent[0] and child[1:len(parent)] == parent[1:]


def split_book(raw):
    """Yield full path bytes, including depth. Order and multiplicity matter."""
    at = 0

    def path():
        nonlocal at
        start = at
        require(at < len(raw) and 0 < raw[at] <= 160, "boundary depth")
        at += 1 + 3*raw[at]
        require(at <= len(raw), "short boundary")
        return raw[start:at]

    while at < len(raw):
        src = path()
        require(at+4 <= len(raw), "missing boundary count")
        n = struct.unpack_from("<I", raw, at)[0]
        at += 4
        require(n <= (len(raw)-at)//4, "boundary count")
        yield src, [path() for _ in range(n)]


def counts(raw):
    jobs = closed = exports = 0
    for root, exits in split_book(raw):
        require(all(path_matches(root, x) for x in exits), "unrelated exit")
        jobs += 1
        closed += not exits
        exports += len(exits)
    require(jobs > 0, "empty batch")
    return dict(jobs=jobs, closed=closed, exports=exports)


def outstanding(raw):
    """An independent exact path check, including transfers between classes of jobs."""
    starts, exits = set(), set()
    for root, children in split_book(raw):
        require(root not in starts, "duplicate root")
        starts.add(root)
        for child in children:
            require(path_matches(root, child), "invalid descent")
            require(child not in exits, "duplicate transfer")
            exits.add(child)
    return sorted(starts - exits), sorted(exits - starts)


def check_all(raw):
    starts, owed = outstanding(raw)
    require(starts == sorted(map(opening, range(48))) and not owed,
            "expected all 48 starts and zero outstanding paths")


@dataclass(frozen=True)
class Batch:
    name: str
    first: int
    stop: int
    decisions: int
    archive: int | None = None

    @property
    def terminal(self):
        return self.archive is None and self.first <= LEAF < self.stop


def batches(index):
    """Pack whole journal jobs, then exact preorder intervals of the older trees."""
    require(set(TREES) == HISTORICAL and sum(v[0] for v in TREES.values()) == ARCHIVED,
            "wrong archive scope")
    first = total = serial = 0
    for i, (_, n, *_) in enumerate(index["frames"]):
        amount = n + (i == LEAF)
        require(0 < amount <= LIMIT, "oversized job")
        if total + amount > LIMIT:
            yield Batch(f"s{serial:04d}", first, i, total)
            first, total, serial = i, 0, serial + 1
        total += amount
    yield Batch(f"s{serial:04d}", first, len(index["frames"]), total)
    for k in sorted(TREES):
        n = TREES[k][0]
        for i in range(0, n, LIMIT):
            end = min(n, i + LIMIT)
            yield Batch(f"a{k:02d}-{i//LIMIT:02d}", i, end, end-i, k)


def tree_books(binary, data, k, part=-1, output=None):
    n, pin = TREES[k]
    require((part < 0) == (output is None), "archive mode")
    raw = checked(data / "archive" / f"{k}.tree", pin)
    require(len(raw) == 4*n, "archive length")
    args = [binary, str(k), str(LIMIT), str(n), str(part), str(output or "-")]
    books = subprocess.check_output(args, input=raw, timeout=120)
    pos = 0
    result = []
    for _ in range(0, n, LIMIT):
        size, = struct.unpack_from("<I", books, pos)
        pos += 4
        require(0 < size <= len(books)-pos, "bad archive boundaries")
        result.append(books[pos:pos+size])
        pos += size
    require(pos == len(books), "extra archive boundaries")
    return result


def read_index(data):
    index = json.loads(checked(data / "schedule/frame-index.json", INDEX))
    require(set(map(int, index["classes"])) == CLASSES and len(index["tips"]) == 908
            and len(index["frames"]) == 85_931, "wrong journal scope")
    require(index["frames"][LEAF][1:4] == [44_365, 40, 865], "wrong terminal job")
    return index


def block(index, number):
    return f"schedule/blocks/{number:06d}-{index['tips'][number-1]}"


def input_pins(index):
    yield "schedule/frame-index.json", INDEX
    yield "schedule/opening.json", ORIGIN
    yield "schedule/frontier.json", FINAL
    for j, tip in enumerate(index["tips"], 1):
        yield block(index, j), tip
    for k, (_, digest) in TREES.items():
        yield f"archive/{k}.tree", digest


def numeric(values):
    return isinstance(values, list) and all(type(x) is int for x in values)


def endpoint(entry):
    key, state = entry
    require(numeric(key) and 1 <= len(key) < 160 and type(state) is int, "bad job key")
    return tuple(key), state


def parse_frame(index, i, compressed):
    """Accept only the expected numeric job schema and one complete zlib stream."""
    _, n, k, _, _, size, digest = index["frames"][i]
    require(len(compressed) == size and sha(compressed) == digest, f"frame {i} digest")
    stream = zlib.decompressobj()
    plain = stream.decompress(compressed, 65 << 20)
    require(stream.eof and not stream.unused_data and not stream.unconsumed_tail,
            "unfinished, oversized or concatenated frame")
    header, body = plain.split(b"\n", 1)
    obj = json.loads(header)
    root, stats, children, answers, peaks = obj
    require(header == json.dumps(obj, separators=(",", ":"), sort_keys=True).encode(),
            "noncanonical metadata")
    require(numeric(stats) and len(stats) == 4 and stats[2] == (i == LEAF)
            and stats[0] == n + stats[2] and 0 <= stats[1] < 2**32 and answers == [],
            "unexpected journal result")
    require(isinstance(peaks, dict) and set(peaks) == {"connected", "decisions", "line", "placed"},
            "unexpected peak fields")
    for item in peaks.values():
        require(set(item) == {"decisions", "literals", "score", "visit"} and
                numeric([item["decisions"], item["score"], item["visit"]]) and
                numeric(item["literals"]) and len(item["literals"]) == 160, "unexpected peak value")
    key, state = endpoint(root)
    depth, = struct.unpack_from("<H", body)
    require(depth == len(key) and key[0] == 2*k and k in CLASSES and len(body) <= 64 << 20,
            "journal class or depth")
    path = bytearray([depth])
    for j, (x, p) in enumerate(struct.iter_unpack("<HH", body[2:2+4*depth])):
        require(x < 160 and p < 960 and p % 2 == hand(x), "job pose")
        if j:
            require(p == key[j], "job key suffix")
        else:
            require(opening(k) == struct.pack("<BBH", 1, x, p), "class start")
        path.extend(struct.pack("<BH", x, p))
    require(len(path) == 1+3*depth and len(body) % 2 == 0, "short body")
    return (key, state), bytes(path), stats, [endpoint(c) for c in children], body


def journal_books(data, index):
    """Before any proof work, follow every exported identity to its actual recipient.

    Metadata gives poses without seats. Obtain the latter from the explicit root
    of each recipient. The later independent C++ replay must recover the very
    same transfers from the sender's body and in the original order.
    """
    initial = json.loads(checked(data / "schedule/opening.json", ORIGIN))["data"]
    final = json.loads(checked(data / "schedule/frontier.json", FINAL))["data"]
    journal = final["journal"]
    require(initial["identity"] == final["identity"] and not final["remaining"]
            and not final["answers"] and journal["origin"] == ORIGIN and
            journal["tip"] == index["tips"][-1] and journal["openings"] == index["classes"],
            "wrong journal origin or conclusion")
    owed = dict(map(endpoint, initial["remaining"]))
    require(len(owed) == len(initial["remaining"]) == 36 and
            set(owed) == {(2*i,) for i in CLASSES}, "wrong 36 roots")
    roots, requests = {}, []
    totals = {str(i): [0, 0, 0, 0] for i in CLASSES}
    i = offset = length = 0
    previous = ORIGIN
    for b, tip in enumerate(index["tips"], 1):
        raw = checked(data / block(index, b), tip)
        length += len(raw)
        at = raw.index(b"\n") + 1
        h = json.loads(raw[:at])
        require(h == dict(format="gold-branches-1", index=b, origin=ORIGIN, reader=journal["reader"],
                          prev=previous, count=h["count"], first=i) and h["count"] > 0,
                f"journal block {b} chain")
        previous = tip
        for _ in range(h["count"]):
            size, = struct.unpack_from("<I", raw, at)
            at += 4
            start, n, cls, no, pos, span, _ = index["frames"][i]
            require((start, no, pos, span) == (offset, b, at, size), "frame sequence")
            (key, state), path, stats, children, _ = parse_frame(index, i, raw[at:at+size])
            require(owed.pop(key) == state and key not in roots, f"job {i} identity")
            roots[key] = path
            exits = []
            for child, signature in children:
                require(child not in owed and child not in roots and child[:len(key)] == key
                        and len(child) > len(key), "duplicate or unrelated export")
                owed[child] = signature
                exits.append(child)
            requests.append((key, exits))
            row = totals[str(cls)]
            for j, value in enumerate(stats):
                row[j] += value
            row[3] %= 2**64
            at += size
            offset += n
            i += 1
        require(at == len(raw), "trailing block data")
    require(not owed and i == journal["jobs"] == 85_931 and length == journal["bytes"] == 5_563_634_046
            and offset == ORDINARY and totals == index["classes"], "journal census mismatch")
    for key, exits in requests:
        yield roots[key] + struct.pack("<I", len(exits)) + b"".join(roots[c] for c in exits)


def translate(binary, data, index, batch, dest):
    """Read one batch afresh, never accepting boundaries from the plan as solver evidence."""
    if batch.archive is not None:
        part = batch.first // LIMIT
        books = tree_books(binary / "archive", data, batch.archive, part, dest / "rows")
        (dest / "bounds").write_bytes(books[part])
        return
    if batch.name == "example":
        source = ROOT / "example"
        index = {"frames": {LEAF: json.loads((source / "frame.json").read_bytes())}}
        entry = index["frames"][LEAF]
        compressed = checked(source / "frame.z", entry[-1])
        selected = [(LEAF, compressed)]
    else:
        selected = frame_stream(data, index, batch)
    payload = bytearray(struct.pack("<I", batch.stop - batch.first))
    for i, compressed in selected:
        _, _, stats, children, body = parse_frame(index, i, compressed)
        payload.extend(struct.pack("<5I", len(body), *stats[:3], len(children)))
        payload.extend(body)
    subprocess.run([binary / "schedule", dest / "rows", dest / "bounds", dest / "leaf"],
                   input=payload, timeout=120, check=True)
    leaf = (dest / "leaf").read_bytes()
    require((sha(leaf) == TERMINAL if batch.terminal else not leaf), "terminal mismatch")


def frame_stream(data, index, batch):
    b = None
    for i in range(batch.first, batch.stop):
        _, _, _, no, at, size, _ = index["frames"][i]
        if b != no:
            b = no
            raw = checked(data / block(index, b), index["tips"][b-1])
        yield i, raw[at:at+size]
