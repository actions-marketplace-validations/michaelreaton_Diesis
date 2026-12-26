# Small terms at the edges of the shortcuts

The kernel often answers without doing the plain work: it leaves out proofs in a comparison, or
parameters that a function does not read, or takes over an earlier answer. These files hold small
terms around the conditions of such rules, with the answers of Lean itself.
[`EdgeAgreementTests`](../../Diesis.Tests/EdgeAgreementTests.cs) asks our kernels for the same.

| File | Content |
|---|---|
| `pairs-*.ndjson.gz` | 994 definitions `t.0`, `t.1`, ..: constants with no arguments up to more than they take, at several universes, beta and eta forms, projections |
| `pairs-*.txt` | One line for each, with the numbers of all that Lean's `Kernel.isDefEq` finds equal to it. The two need not have one type |
| `calls-*.ndjson.gz` | 881 declarations `ask.n` that are well typed only if two of the terms are equal. Some have a universe too many or too few |
| `domains-*.ndjson.gz` | 530 calls of functions with a binder whose type is a family over a proof and other binders before it |
| `arguments-*.ndjson.gz` | 32 calls with an argument of nearly the right type, and right ones beside them. The name of each says what Lean answers: `accepted.x` or `refused.x` |
| `computed-*.ndjson.gz` | 244 equations by reflexivity, named in the same way. Each side is data that a definition computes from a proof, or that holds a proof, and something made of it by a recursor, a projection, a quotient or a function |
| `calls-*.txt`, `domains-*.txt` | The numbers of those that Lean accepts, and of those that it refuses |

`436` is Lean 4.36.0 and goes with the default build, `438` is Lean 4.38.0-rc1 and goes with the build
for the rules of 4.38. `pairs-437.txt` has the answers of Lean 4.37.1 to the terms of `436`: it finds 26 more
pairs equal, all with a structure written out in part. To the calls and domains it gives the answers of 4.36.
`arguments-437` is Lean 4.37.1, which accepts two of the arguments that 4.36.0 refuses. Under the rules of 4.38 no such
proof computes data, so there the calls use a proof that is a structure with eta, and Lean accepts most of them.
Of the equations in `computed` Lean 4.36.0 refuses 70, 4.37.1 refuses 50, and 4.38.0-rc1 none.

## How they are made

`Edge0.lean`, `Edge1.lean` and `Edge2.lean` declare the constants. `Pairs.lean`, `Calls.lean` and
`Domains.lean` make the terms, ask Lean and write the export. They need the module `LeanExport` in the
library folder of the toolchain and the compiled `Edge` files in `LEAN_PATH`. The `.keep` files name the
part that stands here. Without `KEEP` the whole pool is written, which is much larger.

```sh
export LEAN_SYSROOT=<toolchain> LEAN_PATH=<folder with the .olean files>
KEEP=$(cat pairs.keep)   lean --run Pairs.lean 4 0 1     > pairs.ndjson   2> pairs.log
KEEP=$(cat calls.keep)   lean --run Calls.lean 0 3 0 100 > calls.ndjson   2> calls.log
KEEP=$(cat domains.keep) lean --run Domains.lean 0 6 0 1 > domains.ndjson 2> domains.log
```

`Arguments.lean` and `Computed.lean` need no `Edge` file: `lean --run Arguments.lean > arguments.ndjson`.

The answers are in the logs: a line `ROW i 0100..` for each term, a line `ask.n accepted` or
`ask.n refused` for each declaration.
