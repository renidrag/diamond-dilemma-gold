# Diamond Dilemma Gold solution

![Diamond Dilemma Gold unfolded, showing one continuous gold loop through all 160 pieces](diamond-dilemma-gold.png)

[Story and interactive 3D view](https://www.diamonddilemma.com/) · [Solution on Zenodo](https://zenodo.org/records/25483963)

I found this arrangement on **14 December 2026**. Two searches that day recorded identical placements and orientations for all 160 pieces.

All 240 joins matched. The original transcription gave two loops. Jaap Scherphuis’s correction to piece 52 joined them without moving a single piece.

## Check the solution

Use Python 3.10 or later. Run this command from the repository root.

```sh
python3 -IB check.py
```

This recovers the board from the two search records and compares it with [the published placement](solution/board.txt). It builds the diamond independently of the solver and follows every gold line. No external Python packages are required.

| Drawing of piece 52 | Connections | Result on this board |
|---|---|---|
| [Original transcription](verification/source/data/catalogue160.txt) | A10–C4 and B9–C2 | Two loops of 351 and 14 segments |
| [Corrected transcription](solution/gold.txt) | A10–B9 and C2–C4 | One loop of 365 segments through all 160 pieces |

**Lean 4 formally proves that this arrangement solves the corrected puzzle.** The [proof](solution/Gold.lean) is self-contained. It requires no axioms. You can check it without running the solver.

Use Lean 4.34.1. I recommend 16 GB of RAM for this proof.

```sh
(cd solution && lean -j1 Gold.lean)
```

The theorem `Gold.solved` establishes that each piece appears once in a valid orientation. All 240 joins match. All 365 gold segments form a single loop.

## Evidence and source code

- **[Discovery record](discovery/)**. Run `python3 -IB discovery/replay.py` with a C compiler to reproduce the job that found the board.

  The replay completes the original search job before reading the saved result. It then compares all 820,286 bytes of the decision record.

- **[CPU solver](solver/)**. The [full search](solver/README.md#corrected-catalogue) with the corrected catalogue reproduced the 14 December arrangement. It exhausted all 48 openings and reported one solution up to rotation. Run `python3 -IB solver/solve.py --example` to repeat the successful branch of that search.
- **[Formal verification](verification/)**. The original transcription admitted no single-loop solution. Lean’s kernel checked the general proofs. A compiled Lean verifier checked 1,718,616,196 decisions across all 48 openings. A [second proof of the corrected solution](verification/Corrected.lean) uses the same definition of a solution.

A [separate GPU search](solver/README.md#edge-matches) based on edge matches alone reported the same arrangement. The Lean proofs do not establish uniqueness.

**Rob Gardiner**
