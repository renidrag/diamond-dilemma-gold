# Formal verification of Diamond Dilemma Gold

[Story and interactive 3D view](https://www.diamonddilemma.com/) · [Solution on Zenodo](https://zenodo.org/records/25483963)

The [original catalogue](source/data/catalogue160.txt) records the gold lines in [Jaap Scherphuis’s drawings](https://www.jaapsch.net/puzzles/diamdil.htm). On 21 December 2026 he confirmed a correction to the connections inside piece 52.

[check.py](../check.py) confirms that only piece 52 differs between the two catalogues. It also compares all 160 entries in the [corrected catalogue](../solution/gold.txt) with the data in the standalone Lean proof.

We used Lean 4 to establish two results.

- **The original transcription has no single-loop solution.**
- **The published arrangement solves the corrected puzzle.**

The [original verifier README](source/README.md) predates the full run. We preserved it unchanged. Use the instructions on this page to repeat the checks.

## Full verification of the original transcription

On **19 December 2026**, we verified all 48 openings using the original search records.

| Measure | Result |
|---|---:|
| Openings covered | 48 of 48 |
| Decisions checked | 1,718,616,196 |
| Search jobs | 90,694 |
| Transfers between jobs | 90,646 |
| Outstanding transfers | 0 |
| Verification batches | 1,979 |
| CPU workers | 48 |
| Verification time, including final review | 11 h 49 min 26 s |

The [Schedule80 checkpoints](schedule80.jsonl) and [final state](schedule80.json) cover 36 openings and 1,473,667,190 decisions. The [earlier search trees](source/trees.json) cover the other 12 openings and 244,949,006 decisions. Each opening counts once.

The [verification report](summary.json) records the counts and SHA-256 hashes for each batch. [check.py](../check.py) checks the report, source files and transfers. It does not repeat the mathematical verification.

## How we checked every branch

1. **Cover all openings.** Exactly one of the ten rotations puts piece 23 on face zero. This face has 16 positions. Each position permits three orientations. These 48 openings cover every possible solution up to rotation. Reflections remain distinct.
2. **Check each exclusion.** The verifier requires a mathematical justification for each exclusion. Any possible solution must remain in at least one branch.
3. **Follow every transfer.** When one job passes a branch to another, the verifier compares the [full sequence of placements](source/src/Gold/Settlement.lean) at both ends. The outgoing and incoming paths must match exactly, including the number of times each path occurs. The number of placements increases at each transfer. This prevents cycles.

**No branch remained open.**

## What Lean checked

| Result | Theorem | Method |
|---|---|---|
| No solution for the original transcription | [`Gold.Campaign.no_answer`](source/src/Gold/Campaign.lean) | The Lean kernel checked the general theorem. Compiled Lean checked the search evidence. |
| Solution for the corrected puzzle | [`Gold.solved`](../solution/Gold.lean) | Standalone kernel proof. No axioms. |
| Same solution under the verifier’s [definition of an answer](source/src/Gold/Line.lean) | [`Corrected.solved`](Corrected.lean) | Kernel proof using Lean’s standard axioms. |

`Gold.Campaign.no_answer` proves that if the catalogue, geometry, batches and transfers pass the checks, no solution exists. The full computation also relies on the compiler, runtime, input readers and driver. There is no single kernel proof of the entire computation.

## Memory and run time for the solution proofs

| Proof | Recommended RAM | Peak resident memory | Run time |
|---|---:|---:|---:|
| Standalone proof (`Gold.lean`) | 16 GB | 8.75 GiB | 79 s |
| Proof using the verifier’s definition (`Corrected.lean`) | 32 GB | 19.77 GiB | 101 s |

These measurements used Lean 4.34.1 with one thread on an M4 Mac. The time for `Gold.lean` includes writing the compiled module. The time for `Corrected.lean` excludes building its imports.

## Check the published solution

Run all commands from the repository root. For this proof, you need only Lean 4.34.1.

```sh
(cd solution && lean -j1 Gold.lean)
```

Each of the 160 pieces appears once in a valid orientation. All 240 joins match. All 365 gold segments form one closed loop. You can check this proof without running the solver.

## Check one complete search job

Use a little-endian Linux or macOS machine. Install Python 3.10 or later, a C++17 compiler available as `c++`, and Lean 4.34.1 with Lake. No external Python or Lean packages are required. Allow several GiB of free disk space.

Restore the verifier once to a new directory. Keep `build/historical` unchanged. Use a new work directory for each run.

```sh
python3 -IB verification/prepare.py build/historical
```

This checks every restored file against the original [manifest](source/release.json). Now check the Schedule80 job that reached the published arrangement.

```sh
python3 -IBu build/historical/check.py example --workers 2 --work build/example
python3 -IB build/historical/test_release.py build/example
```

The first command builds the verifier and rechecks the Lean declarations with `leanchecker --fresh`. It checks the catalogue, geometry and recorded decisions. The second command tests the verifier with invalid data.

This job covers all arrangements that start with the same eight placements in the original transcription. The verifier checked 44,365 branching decisions and one final case.

On the path to the complete board, the solver chose 21 placements and inferred the other 139. The board had two loops. The verifier ruled out **every single-loop completion of those 21 placements**, including any alternative to the 139 inferred placements.

## Check the solution against the verifier’s definition

Use the Lean modules built by the example above.

```sh
(
  set -e
  cd solution
  mkdir -p ../build/solution
  lean -j1 -R .. -o ../build/solution/Gold.olean Gold.lean
  LEAN_PATH=../build:../build/example/build/src/.lake/build/lib/lean \
    lean -j1 ../verification/Corrected.lean
)
```

`Corrected.solved` proves `Gold.Line.Answer catalogue board`. It uses only propositional extensionality, choice and quotient soundness. The proof needs no search records.

## Reproduce selected batches

The [original verifier](source/) refers to seven volumes of search records (about 6.1 GiB). We omitted these volumes from the repository. [replay.py](replay.py) uses the [CPU solver](../solver/) and recorded starting paths to reconstruct the decisions.

Run `prepare.py` first if you have not already done so. You also need a C compiler available as `cc`.

**Check three batches, including the one that reached the complete board.** These cover 2,011,989 decisions.

```sh
python3 -IBu verification/replay.py --source build/historical --work build/sample \
  --workers 4 --batch s1631 --batch a16-09 --batch a18-02
```

**Check all of opening 00.** These two batches cover 1,245,790 decisions. Expect one starting branch and no outstanding transfers.

```sh
python3 -IBu verification/replay.py --source build/historical --work build/opening-00 \
  --workers 4 --batch a00-00 --batch a00-01
```

The C++ program generates certificates for the exclusions. The driver compares the hashes of the decisions, paths and certificates with the original report. Compiled Lean checks the certificates and returns the paths for the transfer check.

We tested reconstruction on these five batches. The full verification on 19 December used the original records for all 1,979 batches.

## Reproduce the full verification

Allow at least 10 GiB of free disk space. The driver checks one batch at a time and deletes its temporary files. It writes hundreds of GiB in total. Allow extra time to reconstruct the decisions. The original run used the saved records.

```sh
python3 -IBu verification/replay.py --source build/historical --work build/full \
  --workers 8 --all
```

A successful run covers all 48 openings and leaves no outstanding transfers. The driver checks that `build/full/summary.json` matches the [original report](summary.json) byte for byte. On success, it prints

```text
All 48 original openings verified, 1,718,616,196 decisions. No single loop.
```

### Resume an interrupted verification

The driver saves progress after each group of up to 128 batches. To resume, repeat the same command with `--resume`. Use this option only with your own trusted local workspace. For an independent check, start with an unused directory.

See [data formats and trust boundaries](source/FORMATS.md) for details.

These results do not establish uniqueness for the corrected puzzle.
