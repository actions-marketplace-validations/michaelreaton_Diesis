# Diesis Largo in detail

[README.md](README.md) has the claim in short. This page says how the checker works, what exactly is proved, what is trusted, and what the checker accepts.

## How it works

con-leche is a Lean checker, written in Lean, with a proof that it accepts no contradiction. Its check of a declaration is a set of Lean functions.

1. **The program.** [Translator.lean](Proofs/Translator.lean) turns these 1,238 functions into programs of a very small language about trees, and proves for each one: if the program gives anything, it gives what the function gives.
   Three of them are asked from outside: the check of a declaration, the reading of some values that it compares with, and whether a declaration is stored. The last one is ours ([CheckedFunctions.lean](Proofs/CheckedFunctions.lean)).
   [Steps.lean](Proofs/Steps.lean) writes them as numbers into [CheckedProgram.cs](Diesis.Largo.Machine/CheckedProgram.cs), 321 tables that are compiled into the machine.
2. **The machine.** [Machine.cs](Diesis.Largo.Machine/Machine.cs) keeps facts of the form "with these locals, this program gives this value". Twelve public methods make one new fact each from facts that are already there, or throw. Seven more change something else, such as adding a value. `Machine.Checked()` is the only way to a machine: its constructor is private, and no other assembly is a friend of this one.
   After the check, `Acceptance.Of` asks for each declaration that the reader has handed over whether it is stored. There is no other way to an `Acceptance`, and the checker says `accepted` only with one.
3. **The model.** `diesis --model` reads the compiled methods and tables of the machine and writes down in Lean what they do ([Compiled.lean](Proofs/Compiled.lean)).
4. **The proof.** The tables have the numbers of the program ([Numbers.lean](Proofs/Numbers.lean)). Whatever is called, in whatever order, every fact of the machine is right. So a declaration that the machine stores was accepted by con-leche's check, and con-leche's theorem says the rest.
5. **The search.** [Interpreter.cs](Diesis.Largo.Checker/Interpreter.cs) decides which facts to ask for. It has no proof and needs none: the machine refuses a wrong step.

## What is proved

`Machine.accepted_is_stored` in [Stored.lean](Proofs/Stored.lean):

> `Machine.Checked()` gives a machine. Then any of its 19 public methods that change something are called, one after the other, in any order, with any arguments, and none of them throws. Then `Acceptance.Of` gets a list of declarations, and does not throw. Then
> - the environment that the machine holds is one that con-leche's pure check has reached from nothing, declaration by declaration,
> - no constant in it has the type `∀ (p : Prop), p`,
> - and each declaration of the list is stored in it.

What *stored* means:

| declaration | what the environment has |
|---|---|
| theorem, opaque constant, axiom, quotient | a constant with the same name, universe parameters and type |
| definition | a definition with the same name, universe parameters, type and value |
| inductive types | for each type, constructor and recursor, a constant with the same name, universe parameters and type |
| `sorryAx` | nothing. The check accepts this axiom and stores it never. Whatever uses it is refused |

So no theorem in the list says `∀ (p : Prop), p` (`Machine.no_accepted_theorem_says_everything`).

- **Axioms of the proof:** `propext`, `Classical.choice` and `Quot.sound`. Lean 4.37.0 checks it.
- **Assumption:** like con-leche's own theorem, it assumes a model of set theory, `SetTheory V`: extensionality, pairs, unions, power sets, foundation, replacement for every Lean function, and an endless chain of Grothendieck universes, each a member of the next. That there is such a model is a real assumption. It is not one of the three axioms.
- **Axioms in the files it checks** are another matter. con-leche's check stores `propext`, `Classical.choice`, `Quot.sound`, and also `Lean.trustCompiler`, `Lean.ofReduceNat` and `Lean.ofReduceBool`, each only in the exact form for which con-leche has a justification. It accepts a declaration of `sorryAx` without storing it, and refuses whatever uses it. It declines every other axiom.

The theorem does not say that a call succeeds, not even `Machine.Checked()`; that good proofs are accepted is tested only.
It speaks of the declarations that are handed over, not of the file they were read from. It doesn't say that the proof *in the file* is the one that was checked: a theorem stands for its statement, and that has been proved. The kind isn't compared either, so an axiom in the list may be stored as a theorem. Of inductive types it doesn't compare what else is stored, such as the rules of a recursor; con-leche's check makes these itself.

## What is trusted

- **The translation of the compiled methods to Lean.** It is tested, not proved, and this is the largest gap. If `diesis --model` misreads a method or a table, the theorem is about another machine.
- **The models of .NET's own classes.** What `BigInteger`, `List<T>` and arrays do is written by hand in [Dotnet.lean](Proofs/Dotnet.lean). It is compared with .NET by tests only.
- **Two conditions that the proof leaves out.** See [below](#two-conditions-without-a-proof).
- **The compiler and the runtime** of .NET, and the hardware.
- **The caller.** The calls come one after the other, from one thread at a time. A machine in which a call has thrown is not used any more. Arrays that are handed in are not null, and nobody writes into them during the call. Nobody reaches private members by reflection. The tests do that to give a machine another program, and the theorem does not hold for those machines. A `BigInteger` that is handed in has at most 2,147,483,584 bits.
- **The reader.** [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs) turns a file into trees. If it misreads a file, the machine checks something that is not in the file.
- **A few lines of [Checker.cs](Diesis.Largo.Checker/Checker.cs) and [Program.cs](Diesis.Largo.Checker/Program.cs).** They hand the list of the reader to `Acceptance.Of` as it is, say `accepted` if there is an `Acceptance` for as many declarations as were read, and print it.

The search and the order of the declarations need no trust. If they leave out a declaration, or give the machine another one, there is no `Acceptance`.

### Two conditions without a proof

For some methods `diesis --model` writes a second name that ends in `.when` and asks for a condition, because the model may be wrong without it. Lean can't prove such a condition. **Our proofs use the names without it.** So these two reasons are ours, from reading the code, and no proof covers them:

- **`ListGives`: the array that the caller hands in is not the machine's own table of places.** That table is in a private field of [ValueTable.cs](Diesis.Largo.Machine/ValueTable.cs). The machine makes it itself, and no method gives it out or takes one from outside. So a caller has no way to hand it in, except by reflection.
- **`OperateGives`, with `Result` and `Calculate`: no shift makes a number of more than 2,147,483,584 bits,** the most that the model knows. `Calculate` in [Machine.cs](Diesis.Largo.Machine/Machine.cs) first refuses numbers of more than 2^29 bits, and a left shift by more than 2^29. So a shifted number has at most 2^30 bits, and a right shift only makes a number smaller. What is refused throws an exception. The checker then uses the machine no more and doesn't accept the file.

### Proved and tested about the program

- **Proved:** the numbers that `Machine.Checked()` hands to its constructor are the ones of the program, all 261,332 of them. Proved with everything above: through the model of the compiled tables.
- **Tested:** no file can change the program. No file is read for it, and three wrong ones beside the checker change nothing. A machine that gets one changed number by reflection does accept a wrong theorem, so the numbers matter. A fingerprint notices a change of the source without Lean.
- **Neither:** that the assembly you run was built from this source.

`prelude.trees`, the basic declarations and the values that some checks compare with, is still a file. The machine checks it like any other data, and the theorem holds whatever is in it.

## The answers

The checker says `accepted`, `rejected` or `declined`, like con-leche, and how many declarations **the file** has. The basic declarations that come before every file are not counted.

- `accepted` means that every declaration of the file, as it was read, is stored. A `sorryAx` that nothing uses is the exception: it is counted and accepted, but never stored.
- A file with a header and no declarations is accepted, and the answer says that it has none.
- A file of 0 bytes is declined, because it may have been cut off. con-leche accepts it. This is the only answer that differs on purpose; all others come from the limits below.
- How many declarations a file has is known only if the whole file could be read. Otherwise the answer says 0.
- `--facts N` declines a file that needs more than N facts in all. That is exact, and it includes about two million facts for the basic declarations. A file with more than N values is declined while it is read. Nothing is decided by the clock.
- A file that is too large for the machine is declined, never rejected.

## What it accepts

It has the limits of con-leche's check with its own configuration. It has no projections of indexed types, and numbers of at most 134,217,728 bytes. Axioms, definitions, opaque constants and inductive types that say they are unsafe or partial are declined. The same mark on a constructor, a recursor or a whole block is read and has no effect, as in con-leche: what is checked is what they say, not the mark.
The machine has smaller limits of its own. The numbers that it calculates with, not the results, have at most 536,870,912 bits, 67,108,864 bytes. A left shift goes by at most 536,870,912 places, a right shift by at most 2,147,483,647. For a power, the exponent times the length of the base may be about 2^25 words of 32 bits. A file that needs more is declined. The machine holds at most 2^28 values, and as many facts at one time.

Measured on 27 December 2026 with the tests of the [Lean Kernel Arena](https://arena.lean-lang.org): all 514 published ones, and 50 that were offered in open pull requests. With at most 100 million facts for a file, 487 answers are right, none is wrong, and 77 files are declined:

| declined | reason |
|---|---|
| 41 | more than 100 million facts or values: speed tests, and the seven large libraries (cedar, con-leche, cslib, init, mathlib, navier-stokes-euler and std) |
| 17 | a wrong projection. The check that has the proof doesn't decide these; con-leche's faster, cached check rejects them |
| 17 | con-leche declines them too: unsafe or partial declarations, and forged basic declarations |
| 2 | a number that is too large for the machine |

con-leche has 706 test files of its own. With at most 100 million facts, 688 answers are those of its program, and so is the number of declarations where both accept. The other 18 are declined here and decided there: 8 wrong projections, 8 files that need more facts, one large number, and the empty file.

It is slow. Every file costs about two million facts for the basic declarations, and usually about a second. Lean's own `Init.Prelude` needs 87 million facts, about a minute and 1.9 GB. All of `Init` would take about 46 minutes at that speed; nobody has tried it.

## Making it again

`check.sh remake` writes the program and the model again, after a change of the machine or of the translation. `prelude.trees` is made by [WriteTrees.lean](Proofs/WriteTrees.lean) (`Dump.file`, with the last argument `true`).

con-leche is Apache-2.0 like this repository. [NOTICE](NOTICE) says what comes from it.
