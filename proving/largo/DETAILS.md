# Diesis Largo in detail

[README.md](README.md) has the claim in short. This page says how the checker works, what exactly is proved, what is trusted, and what the checker accepts.

## How it works

con-leche is a Lean checker, written in Lean, with a proof that it accepts no contradiction. Its check of a declaration is a set of Lean functions.

1. **The program.** [Translator.lean](Proofs/Translator.lean) turns 1,239 functions into programs of a very small language about trees, and proves for each one: if the program gives anything, it gives what the function gives.
   Three of them are asked from outside: the check of a declaration, the reading of some values that it compares with, and whether a declaration is stored. The last one is ours ([CheckedFunctions.lean](Proofs/CheckedFunctions.lean)).
2. **The numbers.** [Compiling.lean](Proofs/Compiling.lean) writes these programs as 151,299 numbers for a machine with a stack, and 7,581 more that say where each function begins, how many values it takes, whether its answers are remembered, and which constants there are. They stand in [CheckedProgram.cs](Diesis.Largo.Machine/CheckedProgram.cs) and are compiled into the machine. Nothing is proved about this step, and nothing needs it: see 5.
3. **The machine.** One loop ([Runner.cs](Diesis.Largo.Machine/Runner.cs)) goes through the numbers. It knows eleven instructions, such as "make a tree", "call a function" and "go on by the tag of this tree". Its calls stand on a stack of its own.
   Every tree is kept once ([TreeTable.cs](Diesis.Largo.Machine/TreeTable.cs)), so two trees are the same if their places are. What some functions have given is remembered ([AnswerTable.cs](Diesis.Largo.Machine/AnswerTable.cs)). Beside a term stands which variables it can have, and a walk through a term stops where there is nothing to do ([Cutoffs.lean](Proofs/Cutoffs.lean)).
   `Machine.Checked()` is the only way to a [machine](Diesis.Largo.Machine/Machine.cs): its constructor is private, and no other assembly is a friend of this one. After the check, `Acceptance.Of` asks for each declaration that the reader has handed over whether it is stored. There is no other way to an `Acceptance`, and the checker says `accepted` only with one.
4. **The model.** `diesis --model` reads the compiled methods and tables of the machine and writes down in Lean what they do ([Compiled.lean](Proofs/Compiled.lean)). So the numbers in the proof are those of the compiled assembly, not those of the source or of step 2.
5. **The proof.** Three parts meet:
   - *The numbers are the program.* For each of the 1,239 functions, Lean's kernel compares the numbers in the compiled tables with the program of this function ([Matching.lean](Proofs/Matching.lean)). It is proved that numbers which pass this comparison run like the program ([ComparedNumbers.lean](Proofs/ComparedNumbers.lean)). One wrong number, and the proof fails.
   - *The loop runs the numbers.* Whatever `Run` returns is what the numbers give ([LoopRight.lean](Proofs/LoopRight.lean)). This includes the tables, what is remembered, and where walks stop.
   - *Nothing gets in between.* The machine starts with the numbers of its own tables ([Loaded.lean](Proofs/Loaded.lean)). Whatever is called, in whatever order, what it holds as accepted was accepted by con-leche's check ([Checking.lean](Proofs/Checking.lean), [Reachable.lean](Proofs/Reachable.lean)). con-leche's theorem says the rest.

## What is proved

`Machine.accepted_is_stored` in [Stored.lean](Proofs/Stored.lean):

> `Machine.Checked()` gives a machine. Then any of its public methods and `Acceptance.Of` are called, one after the other, in any order, with any arguments, and none of them throws. Then `Acceptance.Of` gets a list of declarations, and does not throw. Then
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

The theorem does not say that a call succeeds or ends, not even `Machine.Checked()`; that good proofs are accepted is tested only.
It speaks of the declarations that are handed over, not of the file they were read from. It doesn't say that the proof *in the file* is the one that was checked: a theorem stands for its statement, and that has been proved. The kind isn't compared either, so an axiom in the list may be stored as a theorem. Of inductive types it doesn't compare what else is stored, such as the rules of a recursor; con-leche's check makes these itself.

## What is trusted

- **The translation of the compiled methods to Lean.** It is tested, not proved, and this is the largest gap. If `diesis --model` misreads a method or a table, the theorem is about another machine.
- **The models of .NET's own classes.** What `BigInteger`, `List<T>` and arrays do is written by hand in [Dotnet.lean](Proofs/Dotnet.lean). It is compared with .NET by tests only.
- **Two conditions that the proof leaves out.** See [below](#two-conditions-without-a-proof).
- **The compiler and the runtime** of .NET, and the hardware.
- **The caller.** The calls come one after the other, from one thread at a time. After a call has thrown, the machine checks nothing more and gives no `Acceptance`; the checker only asks it where it has stopped, to say why. Arrays that are handed in are not null, and nobody writes into them during the call. Nobody reaches private members by reflection. The tests do that to give a machine another program, and the theorem does not hold for those machines. A `BigInteger` that is handed in has at most 2,147,483,584 bits.
- **The reader.** [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs) turns a file into trees. If it misreads a file, the machine checks something that is not in the file.
- **A few lines of [Checker.cs](Diesis.Largo.Checker/Checker.cs) and [Program.cs](Diesis.Largo.Checker/Program.cs).** They hand the list of the reader to `Acceptance.Of` as it is, say `accepted` if there is an `Acceptance` for as many declarations as were read, and print it.

The order of the declarations needs no trust. If it leaves out a declaration, or gives the machine another one, there is no `Acceptance`.

### Two conditions without a proof

For eleven methods `diesis --model` writes a second name that ends in `.when` and asks for a condition, because the model may be wrong without it. Lean can't prove such a condition. **Our proofs use the names without it.** So these two reasons are ours, from reading the code, and no proof covers them:

- **`DifferentPlaces`: no two of the arrays are the same one.** A method that writes into one of them would change the other one too, and the model doesn't know that. It is asked for the arrays that the machine keeps (its program, the trees, what is remembered, the stack, and which values it has given), and for an array that the caller hands in.
  Each array that the machine keeps is made with `new` by the object that keeps it, in a field of its own. (Until its constructor is done, one field of `Runner` has .NET's shared empty array, into which nobody can write.) All these fields are private. The constructor of [Runner.cs](Diesis.Largo.Machine/Runner.cs) copies the arrays it gets. No public method gives an array out. So no two fields can have the same one, and a caller has no way to hand one in, except by reflection.
- **`BigIntegersFit`: no shift makes a number of more than 2,147,483,584 bits.** In .NET 10 and 11 a shift can do that, and the model knows none that large.
  `Calculate` in [Calculator.cs](Diesis.Largo.Machine/Calculator.cs) is the only method that shifts a `BigInteger`. It first refuses numbers of more than 2^29 bits, and doesn't shift by more than 2^29. So a shifted number has at most 2^30 bits, and a right shift only makes a number smaller. What is refused throws an exception, and the checker then doesn't accept the file.

### Wrong models that were found, and this machine

In December 2026 wrong models were found and repaired in `diesis --model`. We looked through every instruction of the compiled machine and of `Acceptance` for the patterns behind them. It has none:

- **A generic struct or sealed class that answers an interface** ([#210](https://github.com/michaelreaton/Diesis/issues/210)): the machine calls no method of an interface, and has no generic type and no struct of its own.
- **A span that lies in something else** ([#211](https://github.com/michaelreaton/Diesis/issues/211)): it has no span and no `ref` parameter. The one address of an element, in `_given[word] |= ...`, is used at once and given to nobody.
- **A static constructor that is left out** ([#212](https://github.com/michaelreaton/Diesis/issues/212)): the only one is that of `CheckedProgram`, a static class. It fills the tables, and the model reads them.
- **A `Memory<T>` whose place in a struct is taken for a smaller one** ([#213](https://github.com/michaelreaton/Diesis/issues/213)): it has no `Memory<T>`. It also has no address of a field, no boxed value, no lambda and no text put together from values.
- **The same array twice:** no public method takes more than one array. Inside, only the constructor of `Runner` takes more, and it reads them and keeps copies. No public method gives an array out, so nobody can hand the machine one of its own. Every array in a field was made by the object that has the field.
- **Null and virtual methods:** no instruction makes a null, and no method of the machine is virtual.

### Proved and tested about the program

- **Proved:** the numbers that the machine starts with are the ones of its compiled tables, and those are the program. A wrong number among the ones that say what is remembered can't make an answer wrong.
- **Tested:** no file can change the program. No file is read for it, and three wrong ones beside the checker change nothing. A machine that gets one changed number by reflection does accept a wrong theorem, so the numbers matter. A fingerprint notices a change of the source without Lean.
- **Neither:** that the assembly you run was built from this source.

`prelude.trees`, the basic declarations and the values that some checks compare with, is still a file. The machine checks it like any other data, and the theorem holds whatever is in it.

## The answers

The checker says `accepted`, `rejected` or `declined`, like con-leche, and how many declarations **the file** has. The basic declarations that come before every file are not counted.

- `accepted` means that every declaration of the file, as it was read, is stored. A `sorryAx` that nothing uses is the exception: it is counted and accepted, but never stored.
- `rejected` means that something in the file is wrong. **It carries no proof.** Mostly it is con-leche's check that says so. In these cases code of [Checker.cs](Diesis.Largo.Checker/Checker.cs), [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs) and [DeclarationOrder.cs](Diesis.Largo.Checker/DeclarationOrder.cs) says it instead, and is only tested:
  - the file breaks the rules of the format, or what it says about an inductive type doesn't fit together,
  - a constant, a number or bytes are used before they are declared,
  - a projection asks for something that isn't there. con-leche's check with the proof only says that it has no such projection. The rule that tells wrong from unsupported is the one of con-leche's faster, cached check,
  - a safe declaration uses one that is marked unsafe or partial. A number uses `Nat`, and a text uses `String`,
  - the file has Lean's quotient types and also a declaration of its own with one of their names.
- `declined` means that Largo can't tell. That is so for everything it doesn't support, and for a file that is too large for the machine.
- A file with a header and no declarations is accepted, and the answer says that it has none.
- A file of 0 bytes is declined, because it may have been cut off. con-leche accepts it.
- con-leche declines a file at the first declaration that says it is unsafe or partial. Largo reads on, and rejects the file if the rest is broken or if a safe declaration uses that one. Apart from the empty file, this is the only difference in the answers that we know of, except for the limits below.
- How many declarations a file has is known only if the whole file could be read. Otherwise the answer says 0.

Nothing is decided by the clock. The machine forgets what its functions have given when it remembers more than eight million answers after a declaration; that changes the time and the memory, and no answer.

## What it accepts

It has the limits of con-leche's check with its own configuration. It has no projections of indexed types, and numbers of at most 134,217,728 bytes. A file with axioms, definitions, opaque constants or inductive types that say they are unsafe or partial is not accepted. The same mark on a constructor, a recursor or a whole block is read and has no effect, as in con-leche: what is checked is what they say, not the mark.
The machine has smaller limits of its own. The numbers that it calculates with, not the results, have at most 536,870,912 bits, 67,108,864 bytes. A left shift goes by at most 536,870,912 places unless the number is zero. For a power of 2 or more, the exponent times the length of the base may be about 2^25 words of 32 bits. The trees have at most 2^30 cells of four bytes, the answers that are remembered at one time as many, and the stack 2^28. A file that needs more is declined.

Measured on 27 December 2026 with the tests of the [Lean Kernel Arena](https://arena.lean-lang.org): all 514 published ones, and 50 that were offered in open pull requests. They had the Arena's own limits of time and 16 GB of memory. 542 answers are right and none is wrong. The other ones:

| tests | reason |
|---|---|
| 12 | declined. They have a basic declaration, such as `Nat` or `Nat.add`, that isn't Lean's own, and con-leche's check knows only those. con-leche declines them too |
| 10 | not done in time: `discarded-argument-chain`, `reachability`, `magma-list-pair-n21`, and the seven whole libraries (cedar, con-leche, cslib, init, mathlib, navier-stokes-euler and std) |

con-leche has 706 test files of its own. 705 answers are those of its program. The other one is the empty file.

cslib, mathlib and navier-stokes-euler were not run to their limits, because the smaller libraries are too late already. These times were taken on a busy computer, and a faster one may finish some more of them. The largest of these tests had 13 GB of memory when its time was over.

## Making it again

`check.sh remake` writes the program and the model again, after a change of the machine or of the translation. `prelude.trees` is made by [WriteTrees.lean](Proofs/WriteTrees.lean) (`Dump.file`, with the last argument `true`).

con-leche is Apache-2.0 like this repository. [NOTICE](NOTICE) says what comes from it.
