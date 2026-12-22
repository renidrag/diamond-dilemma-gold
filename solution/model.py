"""Independent Gold geometry. No search code, floating point or third-party libraries."""
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "verification/source/data/catalogue160.txt"
CORRECTED = HERE / "gold.txt"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def catalogue(path):
    rows = [line.split() for line in path.read_text().splitlines()]
    require([int(label) for label, _ in rows] == list(range(1, 161)), "piece numbers")
    for label, word in rows:
        counts = Counter(word.replace("0", ""))
        require(len(word) == 33 and set(word) <= set("0123") and
                1 <= len(counts) <= 3 and set(counts.values()) == {2}, f"piece {label}")
    return [word for _, word in rows]


def triangles():
    """Subdivide each face using integer weights on the seven large vertices.

    The first five coordinates are the equator. The last two are the poles.
    Adjacent faces describe a shared lattice point by exactly the same tuple.
    Each triangle is clockwise, starting with side A for its first legal turn.
    """
    for face in range(10):
        half, i = divmod(face, 5)

        def point(x, y):
            v = [0] * 7
            v[i], v[(i + 1) % 5], v[5 + half] = 4 - x - y, x, y
            return tuple(v)

        for y in range(4):
            for x in range(4 - y):
                a, b, c = point(x, y), point(x + 1, y), point(x, y + 1)
                yield half, (b, c, a) if half else (b, a, c)
                if x + y < 3:
                    d = point(x + 1, y + 1)
                    yield 1 - half, (d, c, b) if half else (d, b, c)


HAND, TRIANGLES = zip(*triangles())


def seams():
    edges = {}
    require(len(TRIANGLES) == 160 and len(set().union(*TRIANGLES)) == 82, "mesh")
    for x, triangle in enumerate(TRIANGLES):
        for side, a in enumerate(triangle):
            b = triangle[(side + 1) % 3]
            require((a, b) not in edges, "duplicate directed edge")
            edges[a, b] = x, side
    for (a, b), left in edges.items():
        right = edges[b, a]
        if left < right:
            yield left, right


SEAMS = tuple(seams())


def rotations():
    """Five axial rotations and five half-turns interchanging the poles."""
    seats = {frozenset(t): x for x, t in enumerate(TRIANGLES)}
    for swap in (False, True):
        for offset in range(5):
            perm = [(offset + (-j if swap else j)) % 5 for j in range(5)]
            perm.extend((6, 5) if swap else (5, 6))
            mapping = []
            for triangle in TRIANGLES:
                moved = tuple(tuple(v[k] for k in perm) for v in triangle)
                dest = seats[frozenset(moved)]
                other = TRIANGLES[dest]
                shift = other.index(moved[0])
                require(other[shift:] + other[:shift] == moved, "reflected triangle")
                mapping.append((dest, shift))
            require(sorted(y for y, _ in mapping) == list(range(160)), "rotation")
            yield mapping


def images(board):
    for mapping in rotations():
        result = [None] * 160
        for (y, shift), (tile, turn) in zip(mapping, board, strict=True):
            result[y] = tile, 2 * ((turn // 2 - shift) % 3) + HAND[y]
        yield tuple(result)


def board_text(board):
    lines = ["=== GOLD BOARD ==="]
    for face in range(10):
        if face:
            lines.append("")
        lines.append(f"Facet {face}")
        pos = face * 16
        for row, n in enumerate((7, 5, 3, 1)):
            cells = (f"{t + 1}@{r}" for t, r in board[pos:pos + n])
            lines.append("  " * row + " ".join(cells))
            pos += n
    return "\n".join(lines) + "\n"


def read_board(path):
    text = path.read_text()
    board = tuple((int(t) - 1, int(r)) for t, r in
                  (item.split("@") for item in text.split() if "@" in item))
    require(len(board) == 160 and board_text(board) == text, "board format")
    return board


def graph(words, board):
    """Return the two perfect matchings on endpoints (tile, slot), zero based."""
    require(sorted(t for t, _ in board) == list(range(160)), "piece inventory")
    for (t, turn), parity in zip(board, HAND, strict=True):
        require(turn in range(parity, 6, 2), f"orientation of piece {t + 1}")

    inside, across = {}, {}
    for t, word in enumerate(words):
        pair = defaultdict(list)
        for i, digit in enumerate(word):
            if digit != "0":
                pair[digit].append((t, i))
        for p, q in pair.values():
            inside[p], inside[q] = q, p

    require(len(SEAMS) == 240, "edge count")
    for (x, a), (y, b) in SEAMS:
        t, r = board[x]
        u, s = board[y]
        for k in range(11):
            p = t, 11 * ((a + r // 2) % 3) + k
            q = u, 11 * ((b + s // 2) % 3) + 10 - k
            require((p in inside) == (q in inside), f"seam {t + 1} to {u + 1}")
            if p in inside:
                across[p], across[q] = q, p
    require(inside.keys() == across.keys() and len(inside) == 730, "endpoint coverage")
    return inside, across


def circuits(inside, across):
    """One entry endpoint per stroke, ordered by following the line."""
    unused = set(inside)
    while unused:
        p = start = min(unused)
        tour = []
        while True:
            tour.append(p)
            unused.remove(p)
            unused.remove(inside[p])
            p = across[inside[p]]
            if p == start:
                break
        yield tour


def profile(words, board):
    return sorted((len(loop), len({t for t, _ in loop}))
                  for loop in circuits(*graph(words, board)))
