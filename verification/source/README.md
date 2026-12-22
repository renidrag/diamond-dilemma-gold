# Diamond Dilemma Gold · single-loop verification

Can all 160 pieces cover the board, match every marked slot and form one
connected circuit? This package checks a recorded attempt to exclude every
such arrangement. It works offline from the printed catalogue and recorded
branch choices. It does not need the puzzle solver or a GPU.

**Scope matters.** Only a successful `verify --all-48` checks the complete
claim. A successful example closes one subtree. A structural check only
establishes that the list of jobs fits together. The software ships without
a verdict for the full computation.

## Try the small example

Use a little-endian Linux or macOS machine with Python 3.10 or later, a
C++17 compiler with threads available as `c++`, and Lean 4.34.1 with Lake.
The required version is pinned in `src/lean-toolchain`. Install that toolchain
before going offline. No external Lean or Python packages are required.

Verify the downloaded archive against its separately distributed digest.
Extract the release into a clean directory and run these commands from the
directory containing `check.py`. Keep build outputs outside it. Each new
run needs a new path. Two workers suffice for a first run.

```sh
python3 -IBu check.py example --workers 2 --work ../example-check
python3 -IB test_release.py ../example-check
```

This builds the generator and compiled Lean checker, rechecks declarations
with `leanchecker --fresh Main` and audits the physical inputs. The example
contains the whole recorded job that reached a complete edge match with
two circuits. Its 44,365 original splits and one extra challenge give 44,366
checked decisions. Success leaves no exits **from that eight-placement
starting position**. The tests check the original proof digest, reject
deliberately malformed records and exercise the task and transfer checks.

The extra challenge is important. At 21 explicitly chosen placements, the
search inferred the other 139. The verifier demands an explanation for
excluding *every* one-loop completion of those 21 placements. Simply
showing that the particular complete board has two loops would be weaker.

## Work with the recorded traversals

Download all seven `records-NN.tar` volumes to one directory. Together they
occupy about 6.1 GiB. Restore them to a new location. This checks the
published digests, member order and metadata, writes only the named
records and reads them back. It requires 7 GiB free.

```sh
python3 -IB unpack.py ../downloads ../records
```

Choose a command according to the claim you want to check. Each command
below is independent. The worker count is an upper limit for the generator
and the parallel checking phases, which run in succession.

| Command | What a successful run establishes |
|---|---|
| `plan` | Reconstructs all 1,979 batch boundaries from the recorded jobs and archive trees. Compares the exact transfers against the 48 starts. Checks no decision proofs. |
| `replay --batch s1631` | Checks a single named batch. Use any ID from `layout/batches.json`. |
| `rehearse` | Checks nine fixed batches including both source formats, all of archive classes 0 and 19, and the terminal. Leaves other branches outstanding. |
| `verify --all-48` | Regenerates and checks all 1,718,616,196 claims and settles their exact paths with no outstanding transfers. |

```sh
python3 -IBu check.py plan --records ../records --workers 2 --work ../layout-check
python3 -IBu check.py replay --batch s1631 --records ../records --workers 2 --work ../one
python3 -IBu check.py rehearse --records ../records --workers 2 --work ../rehearsal
```

### Full computation

The following is a long CPU job. Choose a worker count appropriate to
available memory and logical processors. Sixteen sessions share the fixed
physical audit across at most 128 batches apiece. Full mode requires
20 GiB free in the work filesystem before each batch. Smaller runs use a
4 GiB floor. Keep the release and traversal files backed up for regeneration.

```sh
python3 -IBu check.py verify --all-48 --records ../records --workers 48 --work ../full-check
```

From another terminal, inspect progress. The word “durable” refers to
completed sessions. Progress messages alone cannot certify success.

```sh
python3 -IB check.py status --work ../full-check
```

For a planned stop, create an empty file named `STOP` in the work directory.
The driver finishes the current session before pausing. Move the file
outside the work directory to continue. After interruption, repeat the
original invocation with `--resume`, including the same worker count.
Only contiguous, fully committed sessions are reused. If interrupted
during the first build, before `run.json` exists, choose a new workspace.

```sh
python3 -IBu check.py verify --all-48 --records ../records --workers 48 --work ../full-check --resume
```

A failed attempt stays private in `attempt-*`. Consult its `errors.log`
and the last progress message. A refusal or a generation limit leaves
the claim open. Keep the exact release, records and failed workspace
for diagnosis. A changed build, missing committed session or damaged
receipt stops recovery. Restore an intact backup or start a new work
directory. Never edit a result to turn a failure into a success.

### Inspect a result

After successful completion repeat the same invocation with `--review`
instead of `--resume`. Review rechecks source and input pins, the recorded
build and session chain, worker totals and the exact Lean transfer check.
The original decision certificates are regenerated only by a new run.

For independent reproduction use a fresh workspace and compare
`final/summary.json` on the two machines. This summary contains the
scope, release identifier, counts, full-path digest and per-batch hashes.
It omits build logs, machine details and timings. A matching digest is
useful for comparison. The evidence for the result comes from running
the check. The example and individual replay keep their proof streams.
Full and rehearsal modes release temporary rows and proofs after durable
per-batch readback. They grant credit only after the complete session
finishes successfully.

## What Lean proves

Start with [Line.Answer](src/Gold/Line.lean). A board uses distinct,
correctly oriented pieces. Every pair of opposite seam slots agrees.
Every printed point is reachable from every other along the wires and
matched seams. The catalogue is in [catalogue160.txt](data/catalogue160.txt).
The puzzle description and drawings are available on
[Jaap Scherphuis's puzzle page](https://www.jaapsch.net/puzzles/diamdil.htm).

[Gold.Campaign.no_answer](src/Gold/Campaign.lean) proves the implication
from the physical audit, the batch evidence and the complete transfer
check. It transports an arbitrary connected solution to an opening with
piece 23 on the reference face. The ten proper rotations reduce 480
placements to 48 classes. Reflections remain distinct.

[Linked.covered_batch](src/Gold/Accounting.lean) checks coverage of
worker blocks. [Linked.closed_batches](src/Gold/Batches.lean) joins the
jobs using [exact path multisets](src/Gold/Settlement.lean). Every transfer
strictly increases depth, preventing a cycle from discharging its own
obligation. Any hypothetical answer would have to follow a retained
branch until it reached an outstanding exit. A successful full run leaves
none.

This is a compiled Lean verification. The kernel checks general theorems.
The compiled program checks the concrete data. The conclusion relies on
correct execution, the input readers, orchestration and the encoded
catalogue and geometry. There is no single kernel-checked proof term for
the entire concrete run. This test cannot establish that the commercial
printing matches the encoding or that the edge match is unique when
multiple circuits are allowed.

See [data formats and trust boundaries](FORMATS.md) to audit the layers.
