# Diamond Dilemma Gold solver

[Story and interactive 3D view](https://www.diamonddilemma.com/) · [Solution on Zenodo](https://zenodo.org/records/25483963)

The solver searches for an arrangement of all 160 pieces that forms one closed gold loop. It uses mathematical deductions to eliminate impossible arrangements.

**The full search needs no knowledge of the solution.** You can run it on a home computer without a GPU or network connection.

## Choose a search

Run all commands from the repository root. Use Python 3.10 or later and GCC or Clang available as `cc`. The Python driver compiles the C engine in a temporary directory. It distributes jobs across CPU cores.

| Scope | What the solver searches |
|---|---|
| `--example` | One selected branch known to reach the published arrangement |
| `--sample` | Up to 163 visits in each of the 48 openings |
| `--all` | All 48 openings to exhaustion |

All modes require exact edge matches. Use `--mode` to select the catalogue and loop rule.

| Mode | Catalogue | Loop requirement |
|---|---|---|
| `gold` (default) | [Corrected](../solution/gold.txt) | One loop |
| `original` | [Original transcription](../verification/source/data/catalogue160.txt) | One loop |
| `edges` | Corrected | Any number of loops |

## Run an example

If you use `--output`, specify a directory that does not yet exist.

```sh
python3 -IB solver/solve.py --example --output build/example-answer
python3 -IB solver/solve.py --example --mode original
python3 -IB solver/solve.py --example --mode edges
```

Each example starts with a known sequence of choices. The decision total includes these choices. The visit count includes the starting position.

| Mode | Supplied decisions | Visits | Decisions to reach the board | Result |
|---|---:|---:|---:|---|
| `gold` | 8 | 55,475 | 22 | One loop. Accepted. |
| `original` | 8 | 44,366 | 21 | Two loops. Rejected. |
| `edges` | 11 | 3,265 | 23 | One loop. Accepted. |

The `gold` and `original` examples start with the same eight choices. The correction to piece 52 changes which loops can form. In the `gold` example, the final decision takes the board from 66 pieces to 160.

The `original` example checks every decision against the [Schedule80 record](../verification/source/example/). Use the [discovery replay](../discovery/) for the earlier search.

## Sample all openings

```sh
python3 -IB solver/solve.py --sample --workers 4
```

The sample reports how many branches remain open. Only `--all` can exhaust the puzzle.

## Run a full search

Choose one command. Adjust `--workers` to suit your CPU. Each run starts all 48 openings from scratch. The search continues after it finds an answer.

**Solve Gold with the corrected catalogue**

```sh
python3 -IBu solver/solve.py --all --workers 8 --output build/gold
```

**Search the original transcription**

```sh
python3 -IBu solver/solve.py --all --mode original --workers 8
```

**Search for edge matches without a loop restriction**

```sh
python3 -IBu solver/solve.py --all --mode edges --workers 8 --output build/edges
```

### Results

If you omit `--output`, the driver creates a directory under `build/` for a full search. For examples and samples, it prints one board per answer.

[The driver](solve.py) checks each complete board with [model.py](../solution/model.py). It validates all ten rotations of each accepted answer. When saving results, it writes all ten boards and `answer.json` before announcing the answer. The first directory is `answer-1/`.

The UTC timestamp records when the driver received the board. A completed full search prints `All 48 opening classes exhausted.`

### Stop a search

Press Ctrl+C or send SIGTERM to the Python driver. It finishes active jobs, saves their answers and exits with a nonzero status.

Saved answers remain valid. An interrupted search must start again. The separate [verification procedure](../verification/) supports resumption.

## Mathematical deductions

### Why 48 openings cover the diamond

The solver places piece 23 first. Only ten other pieces have an edge that matches it.

The diamond has ten rotational symmetries. In any arrangement, exactly one rotation puts piece 23 on face zero. This face has 16 positions. Each position permits three orientations.

**16 × 3 = 48 openings.** These cover all 480 placements of piece 23. Only rotations count as equivalent.

### How the solver eliminates branches

- **Compulsory neighbours.** Seven pairs of sides can only match each other. For example, side C of piece 24 must meet side A of piece 26.
- **Forced placements.** If only one piece and orientation fit a position, the solver places it. This can force further placements.
- **Premature loops.** Every piece has a gold line. If a loop closes early, the remaining lines cannot join it. The `edges` mode disables all loop exclusions.
- **Inventory shortages.** Suppose the same two pieces are the only candidates for three gaps. Filling two gaps leaves no piece for the third.
- **Conditional deductions.** Suppose a gap has four possible placements. If all four force the same placement elsewhere, the solver can make that placement immediately.
- **Precomputation.** The solver stores groups of pieces that can fit around a corner. It uses these tables to rule out impossible combinations.

Heuristics select the next position to test. The solver requires a logical contradiction to discard a branch.

## Source code and tests

The [C search engine](src/) has about 4,300 lines, including headers, comments and blank lines.

- [geometry.c](src/geometry.c) defines the diamond. Each [catalogue entry](../solution/gold.txt) lists sides A, B and C in order. Read the 11 slots on each side clockwise. Reverse the order across a join. Two equal nonzero digits identify one line.
- [search.c](src/search.c) stores the choices for each position in fifteen 64-bit words. Placing a piece removes it from all other positions.
- [bridges.c](src/bridges.c) and [deductions.h](src/deductions.h) check neighbouring positions, rings, paths and competing demands for pieces.
- [corners.c](src/corners.c) builds tables from occupied slots for `gold` and `edges`. The `original` mode uses the historical table.
- [solve.py](solve.py) limits each full-search job to 150,000 visits. Workers reconstruct each deferred branch from its decision path. A failed worker, duplicate path or mismatched fingerprint stops the run.

Run the short tests for the examples, job transfers and invalid boards.

```sh
python3 -IB solver/test.py
```

One test supplies an incorrect fingerprint. Expect one `prefix mismatch` message.

## Recorded searches

All three searches produced identical placements and orientations for all 160 pieces.

| Search | Decisions to reach the arrangement |
|---|---:|
| Original discovery, 14 December 2026 | 24 |
| Schedule80, 14 December 2026 | 21 |
| Publication solver, corrected transcription | 22 |

### Corrected catalogue

I ran the solver with the corrected catalogue to check the code before publication. It reproduced the [arrangement I found on 14 December 2026](../discovery/).

The solver searched all 48 openings from scratch in 7 h 32 min 34 s. It used 48 workers on a 32-core AMD Ryzen Threadripper 3970X.

In opening 40, the last of 22 decisions on the successful path took the board from 66 pieces to 160. The `gold` example starts with the eight choices in the [answer record](gold-answer.json) and repeats that job.

The solver reported the following totals.

```text
2,252,085,388 visits, 4,138,281,018 trials, 133,026 jobs, 0 pending
Trial fingerprint 3430335422438115524
Accepted arrangements up to rotation in this scope: 1
All 48 opening classes exhausted.
```

After the [full Gold search](#run-a-full-search), compare the first saved board with the published board. If the files match, `cmp` prints nothing.

```sh
cmp build/gold/answer-1/board-0.txt solution/board.txt
```

### Original transcription

The [compiled Lean verification](../verification/) ruled out a single-loop solution for the original transcription. It covered all 48 openings.

| Search | Decisions checked | Visits |
|---|---:|---:|
| Earlier 12 openings | 244,949,006 | 244,949,006 |
| Schedule80, remaining 36 openings | 1,473,667,190 | 1,473,667,190 |
| Empty board | 0 | 1 |
| **Total** | **1,718,616,196** | **1,718,616,197** |

The [Schedule80 coordinator](../verification/schedule80.json) counted the empty board once. The verifier counted decisions within the 48 openings.

The original search of the 36 Schedule80 openings took 5 h 08 min 55 s on a 32-core Threadripper with 48 CPU workers.

[openings.csv](openings.csv) lists the historical totals. The `original` mode follows each group’s search order. The other modes use the Schedule80 order for all 48 openings.

### Edge matches

A separate GPU search recorded 125,046,258,168 visits. Its 4,497 jobs covered 2,289,242 starting branches. It reported one arrangement up to rotation.

Two of the three rented machines experienced unauthorised activity during this search. We reproduced the successful branch locally. We did not independently check every negative result. We make no claim of uniqueness. Neither Lean result depends on the GPU search.

The GPU code and logs are not included. Use `--all --mode edges` to run an independent CPU search with the same edge rules.

## Earlier experiments

[estimates.csv](estimates.csv) contains the samples. Each estimate is the arithmetic mean for one rule. Matching draw numbers identify paired samples.

| Change | Samples | Estimated visits |
|---|---|---:|
| Extend deductions from seven cells to longer sections of the boundary | 32 pairs, `seven` and `boundary` | 3.745 trillion → 298 billion |
| Start with piece 23 instead of cell zero, retaining all rotations | 64 pairs, `cell0` and `piece23` | 558.08 billion → 102.42 billion |
| Place piece 23 on face zero | 24 draws, `face0`, each covering 48 openings | 10.48 billion |

Longer boundary checks reduced estimated visits by a factor of 12.6. Starting at cell zero gave about 53 times the estimate for piece 23 on face zero.

These experiments used earlier search rules. Do not multiply these factors to predict run time.
