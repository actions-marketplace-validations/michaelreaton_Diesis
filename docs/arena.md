# Results in the Lean Kernel Arena

**Diesis 1.7.4 placed 5th of 32** in the [26 December 2026 Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405).
It gave the expected verdict on all 502 tests that have one: it accepted
every valid file, rejected every invalid one and declined none. It checked
Mathlib on Lean 4.38.0-rc1 in **15.81 seconds** using eight workers.

**Please update from any earlier version.** Up to 1.7.0, Diesis gives a wrong verdict on some tests that
the Arena added on 24 December 2026: it accepts four invalid files, three of which prove `False`.
See [what was wrong](changes.md#changes-in-171). 1.7.1 to 1.7.3 still accept some other invalid files made by
hand, which [1.7.4 refuses](changes.md#changes-in-174).

## Published Mathlib results

Diesis 1.7.4 used **16.09% fewer retired instructions** on Mathlib than
[1.6.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/51442031595/job/158962808499),
which used 125.96 billion.

| Rank | Checker | Wrong verdicts | Retired instructions | Wall time | CPU time | Peak RSS |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | [lojok](https://github.com/leanprover/lean-kernel-arena/actions/runs/51815458526/job/160190786522) | 0 | 54.31 billion | 45.47 s | 45.28 s | 10.30 GiB |
| 2 | [lean-meat](https://github.com/leanprover/lean-kernel-arena/actions/runs/51871863781/job/160371261903) | 0 | 66.63 billion | 54.96 s | 54.16 s | 13.53 GiB |
| 3 | [bee-lean](https://github.com/leanprover/lean-kernel-arena/actions/runs/51815458526/job/160190786555) | 0 | 73.98 billion | 65.27 s | 64.61 s | 10.90 GiB |
| 4 | [doppio](https://github.com/leanprover/lean-kernel-arena/actions/runs/51665606787/job/159705844070) | 0 | 99.10 billion | 60.68 s | 59.77 s | 10.66 GiB |
| 5 | [**Diesis 1.7.4**](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405/job/160528745743) | 0 | **105.70 billion** | **15.81 s** | 66.99 s | 8.50 GiB |
| 23 | [Lean’s kernel](https://github.com/leanprover/lean-kernel-arena/actions/runs/50504251074/job/155834633679) | 0 | 7,244.98 billion | 649.23 s | 649.06 s | 5.73 GiB |

The table shows the first five places and Lean’s own kernel. The
[live leaderboard](https://arena.lean-lang.org/) ranks checkers by
wrongly accepted proofs, then by wrongly rejected ones, then by Mathlib
instructions. It converts the count to virtual CPU time at six billion instructions per second.
By wall time on Mathlib, Diesis is fourth and aitp is first.

## Diesis 1.7.4 by workload

These [eight-worker measurements](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405/job/160528745743)
include process startup. Wall time measures how long each check took.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 125,019,719 | 21 ms | 114 ms | 60.2 MiB |
| Init | 7,123,377,456 | 1.19 s | 1.22 s | 1.62 GiB |
| Mathlib | 105,696,911,817 | 17.62 s | 15.81 s | 8.50 GiB |

## Measured results

**Diesis 1.7.4** accepted all 268 valid inputs and rejected all 234 invalid
ones in the [published Arena results](https://arena.lean-lang.org/results.json).
Of the 12 cases where either verdict is allowed, it accepted five and rejected
seven. There were no declines or timeouts.

On [Mathlib](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405/job/160528745743),
the kernel checked 812,809 declarations and admitted four axioms after
checking their types. It reported zero failures and zero budget declines.
The [experiment log](history/experiment-log.md#round-23-on-the-arena) compares
the 1.2.0 run with the estimate from the first 100,000 declarations.

For 2.0.0, the builds for Lean 4.36.0, 4.37.0 and 4.37.1 passed 10,453 tests each, and the build for
4.38.0-rc1 passed 10,493, with .NET SDK 11.0.100 on Linux.

The [earlier results](results.md) on Lean 4.36.0 cover eight libraries, with times and memory on
one thread and on eight, and how they moved from build to build.
