"""Check the public inputs, both search records and both circuits. Python 3.10+."""
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
from statistics import fmean
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from discovery.record import discovery, frame, schedule
from verification import prepare
from solution.model import (CORRECTED, HAND, ORIGINAL, SEAMS, board_text, catalogue, circuits,
                            graph, images, profile, read_board, require, rotations)

SOLUTION = ROOT / "solution"


def match_lean(words, board, tour):
    """Match the data embedded in the standalone proof, without evaluating Lean."""
    text = (SOLUTION / "Gold.lean").read_text()

    def numbers(name):
        body = text.split("def " + name + " :", 1)[1].split(":=", 1)[1].split("\n", 1)
        literal = body[0] if name == "baseLoops" else body[1].split("\n]", 1)[0]
        require(re.fullmatch(r"[\s#0-9,()\[\]]+", literal), "unexpected Lean literal")
        return list(map(int, re.findall(r"[0-9]+", literal)))

    require(numbers("digitRows") == [int(d) for row in words for d in row], "Lean catalogue")
    require(numbers("placement") == [n for piece in board for n in piece], "Lean board")
    ids = [6 * t + sum(c != "0" for c in words[t][:k]) for t, k in tour]
    require(numbers("baseLoops") == ids, "Lean tour")


def slot(k):
    return "ABC"[k // 11] + str(k % 11 + 1)


def check_tour(board, words):
    inside, across = graph(words, board)
    tour, = circuits(inside, across)
    lines = ["step,tile,entry,exit,next_tile,next_entry"]
    for step, p in enumerate(tour, 1):
        t, k = p
        _, end = inside[p]
        u, next_slot = across[inside[p]]
        lines.append(f"{step},{t + 1},{slot(k)},{slot(end)},{u + 1},{slot(next_slot)}")
    require(lines == (SOLUTION / "tour.csv").read_text().splitlines(), "CSV tour")
    match_lean(words, board, tour)


def pairings(ends):
    """The first endpoint splits the remaining endpoints into two even intervals."""
    if not ends:
        yield {}
    for i in range(1, len(ends), 2):
        for left in pairings(ends[1:i]):
            for right in pairings(ends[i + 1:]):
                a, b = ends[0], ends[i]
                yield left | right | {a: b, b: a}


def repairs(old, new, board):
    inside, across = graph(old, board)
    fixed, seams = graph(new, board)
    require(across == seams, "a seam changed")
    shared = set.intersection(*({t + 1 for t, _ in loop} for loop in circuits(inside, across)))
    successes = Counter()
    attempts = 0
    for t in range(160):
        ends = sorted(p for p in inside if p[0] == t)
        for replacement in pairings(ends):
            if all(inside[p] == q for p, q in replacement.items()):
                continue
            attempts += 1
            changed = inside | replacement
            if len(list(circuits(changed, across))) == 1:
                successes[t + 1] += 1
                if t == 51:
                    require(changed == fixed, "tile 52 pairing")
    require(set(successes) == shared and attempts == 317 and sum(successes.values()) == 8,
            "single-piece alternatives")
    print(f"{attempts} noncrossing replacements, 8 repairs by tile {dict(successes)}")


def contacts(words):
    sides = [tuple(d != "0" for d in w[i:i + 11]) for w in words for i in (0, 11, 22)]
    partners = [{j for j, b in enumerate(sides) if i // 3 != j // 3 and a == b[::-1]}
                for i, a in enumerate(sides)]
    forced = [(i, j) for i, row in enumerate(partners) if len(row) == 1
              for j in row if i < j and partners[j] == {i}]
    neighbours = {j // 3 for row in partners[66:69] for j in row}
    require(len(forced) == 7 and len(neighbours) == 10, "contact counts")
    print("7 compulsory pairs of sides. Piece 23 has 10 possible neighbours.")


def viewer(board, words):
    """Compare the published interactive data without executing any JavaScript."""
    path = ROOT / "docs/viewer/data.js"
    if not path.exists():
        print("Website data absent. Skipping the optional viewer comparison.")
        return
    source = path.read_text()

    def data(name):
        start = re.search(r"^  " + name + r": ", source, re.MULTILINE).end()
        return json.JSONDecoder().raw_decode(source[start:])[0]

    require(data("examples")[0]["board"] == board_text(board), "viewer placements")
    pairs = data("pairs")
    require(len(pairs) == 160, "viewer pieces")
    for label, word in enumerate(words, 1):
        strokes = sorted([i for i, d in enumerate(word) if d == mark] for mark in set(word) - {"0"})
        require(strokes == sorted(sorted(pair) for pair in pairs[str(label)]), "viewer wiring")
    turn = data("rotations")
    edges = {}
    for x, cell in enumerate(data("cells")):
        require(cell["parity"] == HAND[x], "viewer parity")
        v = cell["vertices"]
        for i, a in enumerate(v):
            edges[a, v[(i+1) % 3]] = x, turn[HAND[x]][cell["sides"][i]]
    joined = {(left, edges[b, a]) for (a, b), left in edges.items() if left < edges[b, a]}
    require(len(edges) == 480 and joined == set(SEAMS), "viewer seams")
    print("Viewer data agrees on placements, wiring and all 240 joins.")


def reports():
    """Reconcile counts, referenced catalogue and terminal. The timings are historical."""
    from verification.source import records

    folder = ROOT / "verification"
    start, hit, end = map(json.loads, (folder / "schedule80.jsonl").read_bytes().splitlines())
    final = json.loads(prepare.checked(folder / "schedule80.json", records.FINAL))["data"]
    journal = final["journal"]
    require(sha256(ORIGINAL.read_bytes()).hexdigest() == final["identity"]["catalogue"],
            "wrong historical input")
    require(start["tip"] == journal["origin"] == records.ORIGIN and
            end["tip"] == journal["tip"] and end["pending"] == end["active"] == 0
            and not final["remaining"] and not final["answers"], "unfinished search")
    require([r["checked"] for r in (start, hit, end)] == [0, 1, 1] and
            all(r["scope"] == final["identity"]["scope"] for r in (start, hit, end)) and
            start["utc"] < hit["utc"] < end["utc"], "Schedule80 checkpoints")
    require(all(end[k] == v for k, v in final["counts"].items()), "search totals")
    peak = final["peaks"]["placed"]
    frame_info = json.loads((folder / "source/example/frame.json").read_bytes())
    meta, _ = frame((folder / "source/example/frame.z").read_bytes())
    placed = meta[4]["placed"]
    require(frame_info[3] == hit["blocks"] and peak["literals"] == placed["literals"] and
            peak["visit"] == 1 + frame_info[0] + placed["visit"], "recorded peak")
    classes = {int(k): v for k, v in journal["openings"].items()}
    require(set(classes) == records.CLASSES and
            sum(v[0] for v in classes.values()) + 1 == end["visits"] and
            sum(v[1] for v in classes.values()) + 48 == end["attempts"], "opening totals")
    totals = Counter()
    with (ROOT / "solver/openings.csv").open() as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 48, "opening count")
    for i, raw in enumerate(rows):
        row = {k: int(v) for k, v in raw.items()}
        k, turn = divmod(i, 3)
        count = classes[i][0] if i in classes else records.TREES[i][0]
        require((row["class"], row["cell"], row["turn"]) == (i, k, 2*turn + HAND[k])
                and row["original_decisions"] == count, "per-opening ledger")
        require(row["edge_answers"] == int(i == frame_info[2]), "reported edge match")
        totals.update(row)
    require(totals["original_decisions"] == records.DECISIONS and
            (totals["edge_jobs"], totals["edge_roots"], totals["edge_visits"],
             totals["edge_trials"]) == (4497, 2289242, 125046258168, 232632519075),
            "reported totals")
    print("Edge-only report sums to 125,046,258,168 visits and one match. Uniqueness remains unproved.")


def estimates():
    values = defaultdict(dict)
    with (ROOT / "solver/estimates.csv").open() as f:
        for row in csv.DictReader(f):
            arm = values[row["rule"]]
            require(int(row["draw"]) == len(arm), "missing or repeated estimate")
            arm[len(arm)] = float(row["estimated_visits"])
    require({k: len(v) for k, v in values.items()} ==
            dict(seven=32, boundary=32, cell0=64, piece23=64, face0=24), "draw counts")
    means = {k: fmean(v.values()) for k, v in values.items()}
    print(f"Ratios of estimated visits. Boundary {means['seven']/means['boundary']:.2f}x, "
          f"piece 23 plus rotations {means['cell0']/means['face0']:.2f}x.")


def main():
    board = read_board(SOLUTION / "board.txt")
    path, first, previous = discovery()
    choices, second, before = schedule()
    require(first == second == board, "the two records and board.txt disagree")
    require((len(path), previous, len(choices), before) == (24, 124, 21, 73), "routes")
    print("Discovery: 24 decisions (124 to 160). Schedule80: 21 decisions (73 to 160).")
    old, new = catalogue(ORIGINAL), catalogue(CORRECTED)
    require([i + 1 for i in range(160) if old[i] != new[i]] == [52], "changed tiles")
    require(len(SEAMS) == 240 and profile(old, board) == [(14, 9), (351, 157)], "original")
    require(profile(new, board) == [(365, 160)], "corrected")
    print("Same 160 placements and 240 seams. Old loops: 351 + 14. Corrected loop: 365.")
    check_tour(board, new)
    print("The CSV tour and Lean inputs agree. Run Lean separately to check the proof.")
    repairs(old, new, board)
    contacts(new)

    poses = [(y, (k - shift) % 3) for g in rotations() for y, shift in g[:16] for k in range(3)]
    require(len(poses) == len(set(poses)) == 480, "rotation coverage")
    copies = set(images(board))
    require(len(copies) == 10 and all(profile(new, b) == [(365, 160)] for b in copies),
            "rotation check")
    print("48 openings cover 480 poses. All ten proper rotations solve Gold.")
    viewer(board, new)
    prepare.prepare()
    reports()
    estimates()


if __name__ == "__main__":
    main()
