# Proofs about compiled C#

A test runs a method on some inputs. A proof covers all of them. This page says how Diesis connects a proof in Lean with a compiled C# method, how to use it in a test project, and exactly what you
trust when such a test is green. If you have not done it yet, begin with [your first proof](first-proof.md): one test that was green, and five commands.

**In short.** A proof covers the claim as it is written, about the compiled code of this method and what it calls. The translation from compiled code to Lean is
[tested and not proved](#what-you-trust). What stands around the method still needs [a cheap test](#how-it-works).

## Which methods are worth it

- **Those that must not miss a case**: limits, overflow, a rule that an object has to keep after any sequence of calls.
- **Those with two ways to one result**: a fast calculation, and a simple one that everybody understands.
- **Those that a test can only sample**, because there are too many inputs. To check a proof takes the same time for any number of them, so it can also be faster than a very long test.
- **Not a simple calculation with a short test that tries everything.** That runs faster than any proof. The first proof of a run takes seconds, since the kernel starts and checks the whole
  file. Each further claim from the same file is almost free. So keep all proofs of a test project in one file. [What it costs](#what-it-costs) has figures.

## How it works

1. `diesis --model Shop.dll Shop.Pricing --out Shop.Tests/Proofs` reads the compiled code (IL, not source) and writes
   a Lean definition for every method, with the library and what else a Lean project needs.
2. You, or an AI agent, prove a theorem about these definitions in Lean. For arithmetic, bits and some claims about loops, [`diesis --propose`](#from-an-old-test-to-a-proof-with-one-command) does both steps by itself. `diesis --prove Shop.Tests/Proofs` builds the folder, checks the
   finished proofs with both kernels, writes them to `proofs.ndjson.gz`, and prints the tests.
3. At every run, one call reads the code of the loaded assembly, makes the
   model again, compares it with the one in the proof, checks the proof with the kernel, and compares the statement
   with the one the test names. No Lean is needed for this.

```csharp
[Fact]
public void A_price_stays_in_its_range() => Proofs.Verify(new CodeClaim
{
    Theorem = "Shop.clamp_moves_into_the_range",
    States = """
        ∀ (price lowest highest : BitVec 32), lowest.toInt ≤ highest.toInt →
        (Compiled.Shop.Pricing.Clamp price lowest highest).returns
          (fun (r : BitVec 32) => r.toInt = max lowest.toInt (min price.toInt highest.toInt))
        """,
    Fingerprint = "…",
    About = [Pricing.Clamp],
    Otherwise = _ => ManyInputs.Clamp(),
});
```

**The old test has to be about the same code.** `Verify` reads the compiled old test each time, without running it, and follows it through its helpers, lambdas and local types.
If it calls a method of your project that the theorem says nothing about, the test fails:

```text
Shop.clamp_moves_into_the_range is proved, but it does not replace the old test. The test uses this, and the theorem says nothing about it:
  Shop.Pricing.Discounted(int, int)
```

So a proof about an example that somebody copied from the product is not taken for one about the product, and nobody can leave a method out without a trace. What
the old test needs only to make its input or to compare results is named in `Apart` or `ApartTypes`, by a reference that the C# compiler checks. A fault there is not noticed any more.
Properties without a body need no mention. If the test calls a method that its class overrides, C# may write down the method of the base class, which has a body of its own. Then both are asked for, and the
base class goes into `ApartTypes`. A call through reflection, or one that .NET makes for you, such as `CompareTo` while a list is sorted, cannot be
read off the code. `CheckByRunning` runs the old test once and names every method of the project that ran: use it on the day on which a proof takes over.

**Code in the test project counts as a part of the test.** A condition that stands beside the test is fine, and the theorem can speak about it. But if the product itself is in the same project as its tests,
`Verify` cannot tell the two apart, and does not report a method of the product that the theorem leaves out. Keep the product in a project of its own.

The build files of the package bring `Proofs/proofs.ndjson.gz` to the test program, and `Proofs` reads it from there. For a file with another name or in another place use
`CodeProofs.Open(path)`, which has the same methods.

`diesis --prove` and `diesis --claims proofs.ndjson.gz` print such a test for each theorem that no other theorem in the file uses, or for those that you name. The message of a failing test has
`States` and `Fingerprint`, too. The definitions behind the statement may stand in any order. When somebody changes `Clamp`, the old test in `Otherwise` runs in place of the proof and is told which method changed and how. The test fails if there is none. A whole
example is in [example](../example/README.md), and [the calendar of .NET](calendar.md) is a larger one.

**An old test that ran is no proof.** It may pass although the change is wrong: that is why there was a proof. So `dotnet test` ends with a warning for each such claim, also when all tests are green:

```text
warning DIESIS001: NOT PROVED: Shop.clamp_moves_into_the_range is not proved for this code, and the old test ran instead, in A_price_stays_in_its_range. …
```

The build files of the package make it from notes in the folder `diesis-not-proved` beside the test program, for runners show nothing of a test that passes. Whoever starts the tests in another
way, such as `dotnet test Shop.Tests.dll` or from an editor, sees no warning. The note is in the output of the test then, if the runner keeps that.

**On a build server the old test does not stand in.** Where `CI` or `TF_BUILD` is `true`, as on GitHub, GitLab and Azure, `Verify` fails in place of running the old test, and says what is
different. `DIESIS_PROOFS_REQUIRED` decides it where you want something else: `1` for such a failure on any machine, `0` for the old test on the build server too. The check refuses
every change of the code, also one that is right: then the proof has to be made again.

**Two kernels.** Diesis has two, written apart from each other, and both check a proof file. `Kernels` in the answer is 2. It is 1 if the second could not finish, and
the message says why. If they contradict each other, nothing is proved.

The second one is many times slower. So on your own machine it is asked **once for each proof file**, and the first one in every run. What is kept is one small file with the day on which
the second kernel accepted the proofs, in `diesis-second-kernel` beside the test program and in `Proofs/.lake/diesis`. Its name is a SHA-256 hash over four things:

- the SHA-256 hash of the proof file, byte for byte;
- the build of the program with the first kernel, and the build of the second one (the module version ids of `diesis.dll` and `Diesis.Second.dll`);
- the version of Lean.

If one of them is another, the name is another, and the second kernel is asked again. Whether the proof fits your *code* is never kept: this is compared in every run. **A build server neither reads
nor writes such a file, so there both kernels check everything each time.** Whoever can write into your output folder can write such a file, but could change the test program just as well. To have
both kernels again, delete the folders, or set `CI=true` for one run.

**Keep a cheap test of what stands around the method.** A proof is about the method that it names. The lines that fetch its input and use its result were in the old test too, and nobody looks at them any more
when it is gone. In a trial on a real program we planted faults, and the first proofs
missed some that the old tests had found, all in the few lines between the proved method and its caller. A second test repaired that. It puts something trivial in the place of the proved method, such as a subclass
that overrides it, and then runs everything around it on every input. That is cheap without the slow calculation. With both, nothing that the old tests had found was missed.

**A method that C# cannot name in a test**, such as one of an internal class, goes into `AboutNames` as a text: `["System.Collections.HashHelpers.FastMod"]`. If several fit, the test fails and lists
them, and you add the types of the parameters or the assembly: `"Shop.Pricing.Clamp(int, int), Shop"`. A name that fits nothing is an error too, and no old test covers it up. An old test can only
reach an internal method of .NET by reflection, which cannot be read off its code. Leave `Otherwise` out for such a claim, and let the old test be a test of its own.

## From an old test to a proof with one command

```sh
diesis --propose Shop.Tests.dll Shop.Tests.PriceTests.Roundtrip --out Shop.Tests/Proofs
```

It says the claim in words and in Lean, looks for three seconds for values that break it, and then tries to prove it, for at most two minutes (`--seconds`). It ends with one of these:

- `NO`, with a call that gives the wrong answer. Nothing is written.
- `PROVED`, and the folder has a file with the claim and its proof. `diesis --prove` checks it with both kernels and prints the test.
- `OPEN`, and the file says what is left, with a `sorry` in the place of the proof.

It can make a claim of these:

| You name | The claim |
|---|---|
| a method that returns `bool` | It returns `true`, for every argument |
| a test with lambdas that return `bool` and use nothing from outside | The same of each of them |
| a test that asks with `Assert`, also in a loop over numbers or about numbers that it draws from `Random` | Each question has the wanted answer, for every number between the limits of the loop or the draw |
| a test that does steps on an object and asks after each of them | No step fails and no question gets the wrong answer, however many steps there are and whatever they draw |
| two methods with the same parameters and result (`--claim same`) | They end in the same way: the same result, or the same exception |
| two methods, of which one takes what the other returns (`--claim back`) | The second one makes of the result what the first one was given |
| a method over an array or list (`--claim first-part`) | The first part of the input gives the first part of the output |

`--given "0 <= used <= capacity"` is a limit for the arguments, and part of the statement. Several are joined with `&&`, or each has its own `--given`. It is yours to say: Diesis does not guess it. **Read the claim before you use the proof.** Whether it is what the old
test meant, only a person can say.

Without help it proves claims about:

- arithmetic, comparisons, bits and masks without loops;
- the first part of the input and the output of a calculation with loops over arrays and lists: running values, windows, a growing list, a result that is one shorter or longer, several loops one after the
  other, in one method or in methods that it calls. It follows both runs at once and finds out what holds of the variables of both before each round;
- two loops over the same array that build up one value, when a round of both does the same;
- steps on an object, when the questions of the test, or simple limits of its numbers, stay true from one step to the next.

For everything else it still looks for values that break the claim, and otherwise says `OPEN`. It never says `PROVED` for something that Lean has not accepted. For the bits it asks Lean's SAT solver, and the answer
is checked again in the kernel by a checker that is proved in Lean, so no further axiom is needed. A claim about a calculation with several loops can take a minute or two. Give it more with `--seconds`.

What a test asks beyond the claim, such as a question after the last round of a loop, is listed in the answer. That part of the test stays a test.

## From a method to a proof, step by step

For a person, and for an AI agent that is given a method and a claim in words. Every step says yes or no in a few lines.

1. `diesis --model Shop.dll Shop.Pricing.Clamp --out Shop.Tests/Proofs --start ClampProofs.lean` writes the model, and a file with an open theorem: its parameters and the
   call are there, and a comment says how such a proof often begins. Models that are in the folder stay. If there is no model, the answer names the instruction and the reason. Then the test stays a test.
2. Write the claim in place of the first `sorry`. **Read it again as a statement about all inputs**: this is the step at which a wrong idea of the method shows. What has to be true
   before the call becomes a hypothesis, and a reader of the test sees it.
3. Prove it. An editor with the Lean extension shows what is left if you open the folder `Proofs`, and so does `lake build` in it. `numbers` proves most claims about code without loops.
   For a loop, take the theorem from the [table below](#proofs-that-come-back-again-and-again) whose line says what your test says.
4. `diesis --prove Shop.Tests/Proofs` builds the folder and checks all finished theorems about models, from all files in it. A theorem with a `sorry` is named and left out. It prints each test in C#, ready to paste.
5. Put the old test into `Otherwise`.
6. Run it with `DIESIS_PROOFS_REQUIRED=1`. If the old test uses more than the theorem speaks about, the message lists what is missing.

After a change of the code, `diesis --model Shop.dll --out Shop.Tests/Proofs` without a name writes the models that are there anew, and step 4 follows.

**After an update of `Diesis.Proving`** a model can look different although your code is the same, because Diesis has learned to say more. Then the test says that nothing is proved, and does not pass by mistake. Do the same
two steps with the new `diesis`, and paste the new `States` and `Fingerprint`. The old proofs often still go through.

**Many attempts at one proof**, by a program or an agent: keep the library checked, and ask the kernel about each attempt with a [`ProofSession`](https://github.com/michaelreaton/Diesis/blob/main/docs/library.md).

```csharp
ProofSession session = ProofSession.Open("library.ndjson");       // lake build DotnetPatterns && lake env leanexport DotnetPatterns Compiled > library.ndjson
CheckResult answer = session.Check("attempt.ndjson");             // lake env leanexport ClampProofs -- Shop.Pricing.Clamp_is_right > attempt.ndjson
bool proved = answer.Declarations.TryGetValue("Shop.Pricing.Clamp_is_right", out DeclarationInfo? theorem) && theorem.IsProved;
```

`IsProved` says that there is a complete proof of *some* statement. That it is the agreed one, and about the code that is loaded, only the test of step 6 says.

If a claim cannot be proved, look for an input against it first: put the edge values in, `int.MinValue` before all others. A proof that does not come is often a fault in the code or
in the claim.

## What is proved in a project, and what is not

```sh
DIESIS_PROOFS_REPORT=$PWD/proofs dotnet test Shop.Tests -c Release
diesis --proved proofs Shop.Tests/bin/Release/net11.0/Shop.dll
```

With `DIESIS_PROOFS_REPORT`, the tests write what they find into a folder, and each old test runs once more beside its proof. So this run takes as long as before there were proofs. It has
two uses:

- **It measures.** `diesis --proved` says how long the old tests took and how long the proofs.
- **It compares.** A test fails if its claim is proved and the old test finds a fault all the same. Then the theorem says less than the test, or the test looks at something else, or Diesis
  has misread the code. All three are worth knowing. Do it once in a while, for example each night.

Then come the methods of each assembly you name: in the statement of a theorem, only called by such a method, with a model and no theorem, and without a model, with the reason. The last
two groups are what only tests look at. It does not say whether a theorem says *enough* about a method: `--all` prints every statement, so that a person can. The exit
status is 0 when each claim is proved and each assembly is the build that the tests have run with.

## What a model is

| C# | Lean |
|---|---|
| `int`, `uint`, and other integers; enums | `BitVec 32` and so on. The sign is in the operation, as in the machine |
| `bool` | `Bool` |
| `char` | `BitVec 16` |
| `Int128`, `UInt128` | `BitVec 128`, as exact as the shorter ones |
| a call | `Dotnet.Outcome α`: `.value r`, `.throws e`, or `.unfinished` for a call that never ends |
| `checked`, division, `throw` | an `if` that ends in `.throws` with the type of the exception |
| a call of another method | its model. Methods of .NET itself are read in the same way, from their own IL, apart from [a few](#what-you-trust) |
| `T[]` | `Array α`. An index outside is `.throws .indexOutOfRange`. The length is `BitVec.ofNat 32 a.size` |
| `List<T>`; `IReadOnlyList<T>`, `IReadOnlyCollection<T>`, `IEnumerable<T>` | the same `Array α`, with the elements in their order. Index, `Count`, `Add`, `Clear`, `ToArray`, and `foreach` have a model. An index outside is `.throws .argumentOutOfRange` |
| `Dictionary<K, V>`, `IDictionary<K, V>`, written to by `d[key] = value` only | `Array (K × V)`: the pairs that were written, in their order. The last pair with a key is the one that counts. The order in which .NET lists them is not in it |
| a lambda, a local function or a method handed to another method of your code | the called method has a model for each function that it is given |
| a `static readonly` number, struct or text | its value. An array becomes a definition with its elements, up to 1,024: `Compiled.Shop.Prices.Rates`. When a number in the table changes, the proof no longer fits |
| `Array.Fill`, `Clear`, `Copy`, `CopyTo`, `List.AddRange` | what they do, with the exceptions of .NET in their order |
| `foreach` | a loop with the number of the next element. A change of the list during it is refused |
| `double` | `Dotnet.Double`, `decimal` is `Dotnet.Decimal`: see below |
| an object that nothing can change after its constructor, such as most records | its fields, as for a struct. Two variables may have the same one |
| `int?`, `(int, long)`, generic types and methods | a structure or a definition for each choice of type arguments: `Stack_of_int.Pop` |
| a struct or class with fields | a `structure` with a field for each of them, those of a base class first. Fields without a model are left out, and the comment above the structure names them |
| a method of an object, an array or object as an argument, `ref`, `out`, `in` | the model is given what is in the place, and gives back what is there afterwards, behind the result: `Outcome (Bool × Stock)` |
| a constructor | `Stock.new`, which gives the new value |
| a loop | `Dotnet.loop`, with one definition for a round. No limit is built in: a loop that does not end is `.unfinished`, and a theorem that says it returns something has to prove that it ends |

`(M x).returns fun r => …` says that the call returns a value, and that the value has a property. It is false for a call
that throws or never ends. `(M x).ifReturns fun r => …` says it only for calls that return: use it where an exception is right, too.

A rule that an object keeps after every call is a theorem about its constructor and each of its methods: the rule holds for a new object, and if it holds before a
call, it holds after it. [Stock.cs](../example/Shop/Stock.cs) is such an object. Look for a method that you forgot: the kernel cannot know that there is one.

Debug and Release builds of the same source give the same model for the shapes in our tests, so a proof lasts from one to the other.
Where they do not, the test reports changed code. It never compares less.

**Everything else is refused, by name.** `diesis --model` prints the method, the instruction and the reason. Among the things
without a model today: `float`, `BigInteger`, texts, spans, reading from a dictionary, a static field that can change, `try`, recursion, a call of a delegate from a field or from the caller of the method that you name, and calls through an interface other than those above.
Objects that can change may stand in an array or a list, and a method may read them there. One that changes such an object is refused, for two places could have the same one. A new array or object may be put into a list or a dictionary if nothing changes it afterwards.
A method with two references that could be to one place is refused too if it writes to one of them: two arrays of one type, or an array and an object with such an array in a field. If the method that calls it gives it two
different ones, the caller has a model.
So is one that gives away an array or object that it goes on using. Copy it, or write the loop yourself, and there is a model. Where a method calls such a method, it has no model either. A text may be handed on into the message of an exception; any other use is refused.

### Numbers with a rounding of their own

Of a `double` or a `decimal` a model says **which calculations are made, and in which order**. The same goes for `Math.Sin`, `Math.Log2` and other functions of `double`, and for sorting an array or list of `double`. What a calculation gives is an unknown function: the same operands give the same
result, and nothing else is known, not even that `a + b` is `b + a`. So you can prove:

- A total that is kept up to date is the one that is calculated afresh, since both add the same numbers in the same order.
- A new way to write a loop makes the same calculations as the old one, for every input.
- Which branch is taken follows from the comparisons that the code makes, a value that is not a number included.

**It does not show that a result is right, or near to anything.** That needs a statement about rounding, and there is none here. A sum in another order is another sum, for a model as for
the machine. That a price has two digits, or that a mean lies between the smallest and the largest value, stays a test. A `decimal` operation can throw, and the model does not know when:
`Outcome` says that both ways throw alike.

A constant is written `Dotnet.Decimal.of 125 2` for `1.25m`: the digits, and how many of them stand behind the point. For a `double` it is `Dotnet.Double.mk` with the 64 bits, and the
number beside it in a comment. In the text of a statement in a C# test both stand as in C#: `1.25m` and `1.25d`.

## What you trust

A green test means: *for all arguments, the statement holds of this compiled method, if the following five things are right.*

**1. The translator.** It is the part of Diesis with no proof of its own. If it misreads an instruction, the theorem is about
something else than the code. Four tests stand against this:

- Every sample method runs in .NET, and the kernel evaluates its model on the same inputs, edge values first. Both have to end in the same way,
  exceptions included. The kernel cannot calculate with `double` and `decimal`. There .NET follows the steps of the model.
- Every simplification that the translator makes is a theorem that the kernel has checked.
- Damaged code has to be refused, and never ends in another error.
- Faults that we planted in the translator, one at a time, are found by these tests wherever a sample uses the place.

These are tests. They do not show that there is no mistake.

A few methods of .NET are not read from their code. Their meaning is written into the translator, and the same tests compare it with the runtime: those of `List<T>`
and of the interfaces to read from one, `Fill`, `Clear`, `Copy` and `Sort` of `Array`, the comparer that records use, the operators and conversions of `Int128`, `UInt128` and `decimal`, the methods of `Math` for `double` and `decimal`, `Math.BigMul`
for numbers of 64 bits, and `Bmi2.X64.MultiplyNoFlags`. For these you trust us and not the IL.

**2. The runtime.** The model says what ECMA-335 says about the instructions. That the just-in-time compiler and the processor do this
is an assumption. So are:

- `Math.Max`, `Math.Min`, `Math.Abs` and their like on integers do what their IL says, although the runtime may replace them. Every other
  method that it replaces is refused.
- A calculation with `double` gives the same for the same operands, wherever in the program it is made. .NET on x64 and Arm64 does so. Which bits stand for "not a number" is left open.
- The processor always gives the same answer to `Bmi2.X64.IsSupported`. A model does not say which: it is `Dotnet.Processor.bmi2X64`, and nothing is known about that. So a theorem
  holds on a processor that has these instructions and on one that has not. Begin its proof with `cases Dotnet.Processor.bmi2X64`. Every other question of this kind is refused.
- A `bool` that comes from outside is 0 or 1. Code with pointers can make others.
- A stack overflow, an end of the memory, or a thread that is stopped can end any call. No model has them.
- An update of .NET may bring other code for a method that yours calls. The test notices, since it reads the code that is loaded.
  It does not notice what is compiled into the runtime itself.

**3. What a caller does.** A model speaks about calls like these, and about no others:

- An array, a list or an object that is handed in is not null, and no field and no element of it that has an array or an object is null.
- What is handed in as an interface such as `IReadOnlyList<T>` is an array or a `List<T>`, and an `IDictionary<K, V>` is a `Dictionary<K, V>`. A class of your own behind the interface can do anything.
- An array has less than 2^31 elements, as all arrays of .NET have. A theorem about an array often needs that as an assumption: `a.size < 2147483648`.
- No other thread changes them during the call.
- Nobody writes to a `static readonly` field, or into an array in one, by reflection or `unsafe` code. Diesis looks for every ordinary write in the assembly, and refuses the field if there is one.

**4. The checker.** It is the kernel of Diesis with its known limits, as for every other proof: see [the design](https://github.com/michaelreaton/Diesis/blob/main/docs/design.md). The proof may rest on
Lean's three axioms `propext`, `Quot.sound` and `Classical.choice`, and on nothing else. A proof with `sorry` or another axiom is not
accepted. This also excludes `native_decide` and `bv_decide`. `bit_by_bit` in `DotnetBits.lean` does what `bv_decide` does, without an axiom.

**5. The statement.** A true theorem can say less than its reader believes. For this reason the text of the statement stands in the test,
with all definitions that it uses, apart from Lean's own and those of the library. Two limits of this text:

- It leaves out types and conversions where a reader sees them from the rest. The fingerprint covers everything, and is what decides.
- It shows Lean's own definitions by name only. A file that comes from somebody else could define `max` in its own way, and the text
  would not show it. Its fingerprint would be different from the one of the real statement. So write the proof file yourself, or have it made from
  Lean sources that you have read.

## Proofs that come back again and again

`diesis --model` writes `DotnetPatterns.lean` beside the models. Each theorem there does one common proof, and leaves what is special about your code: what one step does.

| Your test says | Theorem |
|---|---|
| a loop over an array or a list gives what a simple definition gives | `loop_over_array`, `loop_over_first` |
| the same when a step can throw, as a sum of `decimal` | `loop_over_array_that_may_throw` |
| a loop counts the elements for which something holds | `fold_counts`, after `loop_over_array` |
| the order of the input does not matter | `fold_any_order` |
| a rule holds after every call, whatever the calls are | `rule_after_calls` |
| what is kept up to date is what one would calculate afresh | `kept_equals_afresh` |
| the fast way gives the same as the simple one, step after step | `same_outputs` |
| something about a loop with an index that is not the first element, or with several variables | `loop_returns` and `loop_ifReturns`, with what holds before every round |

`afterCalls call s xs` is an object after a sequence of calls, and `outputs call s xs` is what these calls return. In a statement, write `r.1` and `r.2` for the result
and the object after a call: a `fun (r, s) => …` gives the statement a helper that nobody can read.

## What it costs

Measured with the two [examples](../example/README.md), whole runs of `dotnet test` in alternating turns, on 32 processors of a machine with other work on it (load 26 to 67):

| | Shop: 15 old tests | Shop: 15 proofs | Calendar: 1 proof |
|---|---:|---:|---:|
| your machine, from the second run on | 12 to 14 s | 6 to 7 s | 6 s |
| your machine, the first run with a new proof file | the same | 26 s | 28 s |
| a build server, every run | the same | 23 to 28 s | 22 to 28 s |

- **The first proof of a run** takes 3 s: .NET starts the kernel, and it checks the whole file, 28 MB of text for Shop. With the second kernel it is 20 to 24 s.
- **Each further proof** from the same file takes 0.07 s, mostly to read the compiled method and to compare it.
- **It takes the same time for any number of inputs.** The old tests of Shop try up to five million each. With ten times as many they take ten times as long.

So the old tests of this small example are *faster* than its proofs on a build server. A proof is there for the answer about every input. It also saves time where it stands for tests that take longer than the
proofs do together, such as a heavy calculation that was repeated for many inputs.

**Which .NET.** The packages have a build for .NET 10 and one for .NET 11. Our tests run on both, with each of the four versions of Lean, and each release runs the Shop example on both. Before 2.0.0 we also
did what [your first proof](first-proof.md) says on both, word for word. The calendar is about the code of .NET 11.0.0 and is tested there only. The command `diesis` runs on .NET 11. It takes the code of .NET's own methods from the version that your test project is for, which has to be installed.

## What a model leaves out

- **Text.** The message of an exception is not in the model, only its type. An argument that is a text is not there either.
- **Time and memory.** That a method ends says nothing about how long it takes.
- **Other threads.** What has a model today reads no shared state that can change.
- **Static constructors.** One that only calculates is followed to its end. Every other is refused.
- **An object after an exception.** The model of a call that throws says which exception, and nothing about what the call had changed before.
- **Fields without a model.** A theorem about an object says nothing about the fields that the comment of its structure names, and nothing about those of a class derived from it.

A test for one of these stays a test.
