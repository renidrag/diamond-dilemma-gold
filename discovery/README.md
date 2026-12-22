# Discovery on 14 December 2026

[Story and interactive 3D view](https://www.diamonddilemma.com/) · [Solution on Zenodo](https://zenodo.org/records/25483963)

On **14 December 2026**, I found the exact arrangement that solves Diamond Dilemma Gold.

Later that day, a second search, Schedule80, found the same arrangement. The position and orientation of every piece matched the original discovery.

| Search | First report (UTC) | Branching decisions on this path | Pieces before the final decision |
|---|---|---:|---:|
| [Discovery](checkpoints.jsonl) | 15:31:51.359 | 24 | 124 |
| [Schedule80](../verification/schedule80.jsonl) | 23:39:56.276 | 21 | 73 |

In both searches, the final decision forced all remaining placements. All 240 joins matched.

The original transcription gave two loops. This explains why both searches recorded zero solutions.

On **21 December 2026**, Jaap Scherphuis confirmed an error in his drawing of piece 52. His correction joined all 365 gold segments into a single loop. **I did not have to move or rotate a single piece.**

| Drawing of piece 52 | Connections | Result on this board |
|---|---|---|
| [Original transcription](../verification/source/data/catalogue160.txt) | A10–C4 and B9–C2 | Two loops of 351 and 14 segments |
| [Corrected transcription](../solution/gold.txt) | A10–B9 and C2–C4 | One loop of 365 segments through all 160 pieces |

## Recover the recorded arrangement

Run all commands from the repository root. Use Python 3.10 or later.

The first command prints the arrangement. The second compares it with the [published board](../solution/board.txt). If the files match, `cmp` prints nothing.

```sh
python3 -IB discovery/record.py
python3 -IB discovery/record.py | cmp - solution/board.txt
```

## Repeat the discovery job

You need a C compiler.

```sh
python3 -IB discovery/replay.py
```

The solver starts with the original catalogue and eight recorded choices. The visit limit is 150,000.

**The solver completes the job before reading the saved result or the published arrangement.**

The replay compares all 820,286 bytes of the decision record. These include rejected choices, the complete arrangement and 20 deferred branches.

## Repeat all 285 jobs in the recorded block

```sh
python3 -IB discovery/replay.py --block --workers 4
```

This command repeats one block of the search. The block contains 5,337,469 visits and 9,366,649 trials. The decision records occupy 29,427,342 bytes before compression.

## Inspect the evidence

The search coordinator recorded the UTC times using its local clock. The first table shows the first checkpoint that reported the arrangement in each search.

These three consecutive entries come from the [original log](checkpoints.jsonl). `checked` counts complete boards. `solutions` counts boards that passed the final check.

| Time (UTC) | Block | `checked` | `solutions` |
|---|---:|---:|---:|
| 15:31:30.712 | 1304 | 0 | 0 |
| 15:31:51.359 | 1305 | 1 | 0 |
| 15:32:12.271 | 1306 | 1 | 0 |

[Block 1305](block-1305.bin) contains the complete arrangement in job 383134, frame 233 (counting from zero). Its SHA-256 digest matches the `tip` field in the middle log entry.

```text
1e867ba5789aee2cb5e1e9f509ce21928bc1f06125071dad73061c89ee013921
```

[record.py](record.py) checks the digest and reads the arrangement directly from the block. [check.py](../check.py) compares both search records with the published board and traces the gold lines.
