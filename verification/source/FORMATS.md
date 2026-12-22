# Audit guide

## Reference frame and data

A seat is a triangle numbered 0 through 159. There are ten faces of
16 seats, each in bands of 7, 5, 3 and 1. The two cones have opposite
handedness. See [Physics.lean](src/Gold/Physics.lean) for the neighbour
map, slot orientation and parser. A pose is six times the zero-based
piece number plus a value from 0 to 5. The seat determines the parity.
There are three rotations at a seat. A reflected board is not identified
with its mirror image.

The catalogue has one line per piece, in one-based order. Each line
carries 33 digits. Zero denotes an empty slot. Every nonzero digit
pairs two ends on that piece. Opposing sides are read in reverse order.
The [undirected problem](src/Gold/Line.lean) therefore has a meaning
independent of search order and of any partial-loop test.

The reference input is piece 23 on seats 0 through 15. For class
`k = 3*x + j` the pose at seat `x` is `132 + 2*j + hand(x)`. The
historical trees supply classes 0–5 and 15–20. The remaining 36 classes
use the recorded schedule80 jobs. Both sources must justify the same
obligation even though their original selection orders differ.

The file `physical/archive.raw` supplies numerical tables. It is unrelated
to the twelve historical search trees. Each audited Lean session loads
the wiring, ten rotations, and six successive table layers. It checks
geometry, recovers exclusions and checks the final tables against the
calculation. See [Ground](src/Gold/Ground.lean),
[Recovery](src/Gold/Recovery.lean) and [Main](src/Main.lean).

## Reconstructing the two sources

All binary integers below are unsigned, little-endian. Depth counts
explicit placements only. A solver-implied move does not become an
assumption in the verifier.

* **Ordinary jobs.** `schedule/frame-index.json` fixes each of the 85,931
  compressed frames in the 908 chained blocks. The first line in a
  block is JSON. Each frame has a four-byte compressed length followed
  by one zlib stream. Its first line contains the starting key, counts,
  transfers, answers and peak statistics. The rest is a sequence of
  16-bit words. First come the starting depth and seat/pose pairs.
  Each decision gives a seat in the low byte and a count in the high
  byte. A count byte of 255 introduces an extended count. The low ten
  bits of each choice encode its pose. A type of 1 descends immediately,
  a type of 7 transfers the branch to another job. All other alternatives
  are omitted and need proof. See [schedule.cpp](src/schedule.cpp).
* **The terminal.** A seat byte of 255 is followed by 160 poses. The
  one terminal frame, zero-based 82,385, occurs in block 865. Its
  full board is preserved for comparison. At the same explicit path the
  translator asks about a vacant seat with **no** retained choices.
  This adds one challenge to the 1,473,667,189 ordinary splits.
* **Archived trees.** Each `archive/K.tree` is a preorder of four-byte
  records with depth, split seat, and a two-byte incoming pose. In the
  first record the incoming code is twice the class. In subsequent
  records the pose belongs on the parent's split seat. A child falling
  beyond a batch cut becomes a transfer, even if it skips several
  intervals. See [archive.cpp](src/archive.cpp).

[records.py](records.py) authenticates frame bytes and follows recorded
assignments. For each exported key the recipient supplies the precise
starting seats. During a run, the converter independently follows the
sender's decisions and recovers the same exits. Byte-for-byte agreement
is required. The converter receives no discretion to accept a rejection.

[plan.py](plan.py) packs ordinary jobs without splitting them and cuts
the older trees into intervals of at most 917,504 decisions. The archive
census in `intervals.json` lists decision, root, exit, row-byte and
boundary-byte counts for each interval.

| Input | Decisions | Batches | Jobs | Exports |
|---|---:|---:|---:|---:|
| Ordinary, including the terminal challenge | 1,473,667,190 | 1,707 | 85,931 | 85,895 |
| Twelve historical trees | 244,949,006 | 272 | 4,763 | 4,751 |
| Complete plan | 1,718,616,196 | 1,979 | 90,694 | 90,646 |

The difference between job and export counts is only a useful check.
It cannot distinguish a missing branch from a duplicate. Both Python
and Lean compare full paths. Lean derives the required 48 openings
itself, requires strictly increasing transfer depth and compares exact
multisets including multiplicities.

## Files consumed by the compiled checker

| Object | Encoding |
|---|---|
| Path | Depth in one byte, followed by that many pairs of seat in one byte and pose in two bytes, oldest placement first |
| Row | Path, one-byte split seat, two-byte retained count, then two bytes per retained pose in traversal order |
| Job boundary | Starting path, four-byte exit count and the ordered exit paths |
| Proof | Four-byte nonzero payload length followed by the certificate bytes for exactly one row |

Jobs concatenate in batch order. A job begins with the obligation to
account for its starting path. Each row replaces the next obligation
with the retained children. An exact ordered exit moves the obligation
to a different job. Unconsumed rows, exits or proof bytes are errors.
The certificate for a row must exclude every answer on that path
which would choose a pose outside the retained list. The C++ generator
in [producer.cpp](src/producer.cpp) is untrusted. It has a bounded
search budget. No solution count or failure code from that program
can discharge an obligation.

[StreamProof](src/Gold/StreamProof.lean) checks the mathematical evidence.
[Linked](src/Gold/Linked.lean) applies the result at the current path.
[Partition](src/Gold/Partition.lean) and
[Accounting](src/Gold/Accounting.lean) permit parallel cuts of at most
256 rows within each job. A worker confirms its starting and ending
state and all proofs in between. The caller checks that the returned
block indices are a permutation of the prescribed range. Worker order
and speed have no logical meaning.

## Recovery and publication

A work directory has a private lock. The long-lived checker and active
generator inherit that lock, so a surviving child prevents a second
writer after a crash. A batch is provisional until the driver has
reconciled its counters, confirmed the file digests, read back its
record, and received the exact checked boundaries from Lean. Only then
can its transient rows and certificates be discarded. An interrupted
session must repeat any provisional work.

The final acknowledgement and a successful process exit are required
before atomically committing a session. Each session records its
predecessor, the release and build identity through the run digest,
the complete ordered paths, and hashes of individual inputs and proofs.
The full run rechecks every original file before producing its final
report. Final settlement reads the checked paths from the committed
sessions and compares them with the intended scope.

Keep the release, seven original volumes, and private work directory.
For sharing, use the release, the volumes and only the final
`summary.json` for the stated scope. The summary is deliberately small
and reproducible. It omits raw logs and machine-specific metadata.
Validate SHA-256 pins against a trusted copy. Hashes alone cannot
authenticate a publisher or establish that an untrusted computer ran a
calculation honestly. To independently verify a conclusion, regenerate
the proofs and check the full traversal on trusted hardware.
