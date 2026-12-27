# Diesis Largo

A small and slow checker for Lean 4 proofs, in C#, with a proof of consistency in Lean.

> **The claim:** every theorem that the reader, which has no proof, hands over in a file that Largo accepts is stored by [con-leche](https://github.com/leanprover/con-leche)'s check with the same name, universe parameters and type, and nothing stored has the type `∀ (p : Prop), p`.

**The proof does not cover** the reader of the file, a few lines that hand its declarations over and print the answer, and the step from the compiled C# to the Lean model that the proof is about. All of these are tested, not proved.

**It is not the kernel of Diesis.** That is a different program in `src/`, and nothing here says anything about it. It is no second opinion on con-leche either: the rules are con-leche's own.

## Whose work is what

| from con-leche (Apache-2.0, revision `ee811ae`) | ours |
|---|---|
| the rules: its check of a declaration, more than 1,200 functions in Lean | the translation of these functions into 321 tables of numbers, each one proved |
| the proof that this check accepts no contradiction | the C# machine that runs the tables, about 700 lines, and the Lean proof about its compiled code |
| the basic declarations in `prelude.trees` | the reader, the search and the order of the declarations |

The search and the order need no trust: the machine refuses a wrong step, and at the end each declaration that was read must be stored. [How it works](DETAILS.md#how-it-works)

## What you trust

1. **The step from compiled C# to Lean.** [`diesis --model`](../docs/compiled-code.md#what-you-trust) reads the compiled methods and writes down what they do. It is a program of ours, and this is the largest gap. Wrong models of other methods were found and repaired in 2026. None of the patterns behind them is in this machine. The models of .NET's own classes are written by hand, and [two conditions](DETAILS.md#two-conditions-without-a-proof) are explained and not proved.
2. **The reader** ([ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs)), and a few lines of [Checker.cs](Diesis.Largo.Checker/Checker.cs) and [Program.cs](Diesis.Largo.Checker/Program.cs).
3. **The C# compiler, .NET and the hardware.**
4. **Set theory:** like con-leche's own theorem, ours assumes a model of set theory with an endless chain of universes. Lean's axioms in the proof are the three usual ones.
5. **How the machine is used:** one thread, no reflection, and not again after it has thrown. The checker here does that. [All conditions](DETAILS.md#what-is-trusted)

## Try it

```bash
dotnet run -c Release --project proving/largo/Diesis.Largo.Checker -- FILE.ndjson
```

It reads what [lean4export](https://github.com/leanprover/lean4export) writes, and says `accepted`, `rejected` or `declined` (exit status 0, 1 or 2). `--facts N` declines a file that needs more steps than N or has more values, with about two million steps for the basic declarations. This is a count and not a time, so Largo's own answer is the same on every computer.

## Repeat the proof

```bash
bash proving/largo/check.sh check
```

This makes the model of the compiled machine again, compares it with [Compiled.lean](Proofs/Compiled.lean), and lets Lean check everything. It needs the .NET SDK, elan and git, and about 20 minutes on four processors, most of it for con-leche's own proofs. Lean gets con-leche from GitHub. The theorem is `Machine.accepted_is_stored` in [Stored.lean](Proofs/Stored.lean).

## Numbers

Measured on 27 December 2026 with the 514 tests of the [Lean Kernel Arena](https://arena.lean-lang.org) and 50 more that were offered to it, and at most 100 million steps for a file. No test was stopped by a time limit, as the Arena does it:

| answer | tests |
|---|---|
| right | 487 |
| wrong | 0 |
| declined | 77, of which 41 are too large |

Most files take between one and two seconds. Lean's `Init.Prelude` needs 87 million steps, about a minute. The seven whole libraries (cedar, con-leche, cslib, init, mathlib, navier-stokes-euler and std) are out of reach and are declined. [All numbers, and why files are declined](DETAILS.md#what-it-accepts)
