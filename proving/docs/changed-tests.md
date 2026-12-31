# Run only the tests that a change can reach

```sh
dotnet build -c Release
diesis --changed-tests Shop.Tests/bin/Release/net11.0/Shop.Tests.dll --kept .diesis-tests
```

This runs `dotnet test` on tests that are already built, and leaves out the classes of tests that have passed before and can reach nothing that has changed since then. It needs no proofs, no attributes and no change to the project.
At the end it says what it left out, how long that took when it last ran, and why the rest ran. Tests that run side by side are all counted, so less than that is saved on the clock.

It works for calculating code: parsers, geometry, number formats, rules of a game, prices. **It saves little for tests that work with files, threads, the clock, a database or a network**, because those always run.

## What it saves

We went through the last pushes of two public libraries whose tests calculate much. For each push all tests ran, and this command ran, in alternating order, on four cores with eight threads of a busy machine. The builds are not in these times.

| | Pushes | All tests | With this command | On the clock | Processor time |
|---|---:|---:|---:|---:|---:|
| [ChessLib](https://github.com/rudzen/ChessLib), rules of chess, 467 tests | 10 | 930 s | 462 s | 50 % less | 59 % less, in the nine where we could count it |
| [FixedMathSharp](https://github.com/mrdav30/FixedMathSharp), geometry with whole numbers, 7,710 tests | 14 | 1,672 s | 1,379 s | 18 % less | 35 % less |

In all 26 pairs of runs both ways said the same. One real push of ChessLib breaks 78 tests, and the command names the same 78. One test of it, which fails on our machine before any change, was left out of both ways.

On one core with two threads, which is what GitHub counts as two processors, the same ten pushes of ChessLib took 1,099 s with all tests and 534 s with the command. **The build stays**: with 30 s of it for each push, the saving for build and tests together was
40 percent. FixedMathSharp takes three minutes to build there: its tests took 21 percent less, and build and tests together only 7 percent. GitHub counts whole minutes for each job and has its own steps before the build, so the bill falls by less.

**It has missed no fault that all tests find.** We planted 89 faults in the two libraries, 70 of them chosen by chance, and wrote them down before the first run. All tests together find 51 of them, and so does the command. Nobody finds the other 38, as no test looks there.

**It is all or little.** Where a push did not touch what the slow tests can reach, 82 s became 4 s. Where it did, everything slow ran, and the command costs some seconds of its own. In ChessLib five of ten pushes saved nearly everything, and in FixedMathSharp
six of fourteen saved between 47 and 64 percent. A change to its type for numbers, or a new version of a package, runs every test, as it should.

**Do not use it for a small suite.** A suite of a third library, which runs for less than half a minute, took *longer* with it.

For ChessLib we had looked at seven names in the report and accepted them with `--also`, among them the clock and a package that makes objects. For FixedMathSharp there were three. Without the clock, nothing slow is left out in ChessLib.

Measure it on your own project before you decide. This goes through its last ten pushes and writes a table. It builds and runs the code of the project:

```sh
bash proving/scripts/changed-tests-cost.sh https://github.com/you/shop tests/Shop.Tests/Shop.Tests.csproj 10 /tmp/shop-cost
```

## What it looks at

For each class of tests it follows the compiled code: every method called, every type named with its static constructor and all its virtual methods, constants, tables, texts, attributes, and data of test cases that stand in the code. It makes
one hash of all this. The class is left out only if

- it has passed in an earlier run whose record is in the folder, with exactly this hash,
- every other file beside the tests is the same, byte for byte: packages, settings, data files. Comments (`.xml` beside a `.dll`) and symbols (`.pdb`) do not count,
- .NET, the operating system, what the processor can do, the culture, the time zone, the settings of .NET in the environment, the arguments and this program are the same. A file in the arguments, such as `--settings`, counts with its content, and
  a folder, such as `--test-adapter-path`, with the test adapters, loggers and collectors in it. An argument `@file`, which stands for more arguments, is refused,
- and nothing that it can reach asks for something outside of the program.

Where the code looks for other code by itself, through reflection or a serializer, the class can reach all code of the project, and any change runs it, also one that only reflection sees: the name of a parameter, an attribute of a property, the order of the methods. A package or a part of .NET that this program does not know counts as asking for something outside.

A run in which any test fails is not remembered at all, so a failing test runs again until it passes.

## What always runs

Whatever can reach the clock, chance, threads, files, the network, other processes, questions about the machine or about memory, native code, or a package that is not known. The report names each reason with a method where it was found:

```text
Some classes run every time, because the result of code that they can reach may depend on:
  clock: 46 classes, 235.4 s, such as Chess.Tests.HashTests in Chess.Magic..cctor
```

If you have looked at it and the results do not depend on it, say so, once for each: `--also clock`. In this example the static constructor only prints how long it took. For a package, `--also Some.Package` says that its code asks for nothing outside that
matters, and that it finds your code only through the types and objects that your code gives it. With `--also files`, the files beside the tests are still compared, but others are not. Nothing is accepted unless you write it, and reflection cannot be accepted.

## What is no longer checked

Say this to everybody who relies on the tests:

- **Tests that influence each other.** If a test only passes because another one ran before it, or fails because of what another one left behind, a run without the other one can say something else. Static fields are where this happens.
- **What you accepted with `--also`.**
- **The number of the build** (`Module.ModuleVersionId`). It changes with every comment, so a class that asks for it does not run because of that alone.
- **Files that a settings file names.** The settings file itself counts.
- **Things that nobody can see in the code**, such as a test that fails once in a hundred runs, or code that depends on the order of hash codes of texts, which .NET changes with every start.
- **Coverage.** A run without some tests has a lower coverage. Measure coverage in the full run.

So keep a full run, and make it rare instead of never. Every night, or before a release:

```sh
diesis --changed-tests Shop.Tests/bin/Release/net11.0/Shop.Tests.dll --kept .diesis-tests --all
```

`--all` leaves out nothing. If a test fails there although nothing that it can reach has changed since it passed, the report says so by name. That is the control for everything above.

## On a build server

The folder has to stay from one run to the next. On GitHub that is a cache:

```yaml
- uses: actions/cache@v4
  with:
    path: .diesis-tests
    key: diesis-tests-${{ runner.os }}-${{ github.run_id }}
    restore-keys: diesis-tests-${{ runner.os }}-
- run: dotnet build -c Release
- run: diesis --changed-tests Shop.Tests/bin/Release/net11.0/Shop.Tests.dll --kept .diesis-tests
```

We have not run this file on GitHub yet. A pull request reads what the branch that it goes to has remembered, and cannot write there. GitHub changes the image of its machines about once a week. After that every test runs once.

**What you trust in addition is the folder.** Whoever can write there can say that a test has passed.

The build and the start of the tests still cost what they did. A job that is mostly building gets little from this.

## Arguments

| | |
| --- | --- |
| `--kept FOLDER` | Where to remember. One small file for each test project, target framework and set of arguments |
| `--also NAME` | What the results do not depend on, as the report names it. Can be given several times |
| `--all` | Run every test, and compare |
| `-- ...` | Everything after this goes to `dotnet test`, such as `--settings` or a `--filter` of your own, which stays in force |

It ends with 0 when everything that ran has passed, and with the status of `dotnet test` otherwise. It ends with 3 when it cannot say what ran, such as when the tests were built again in the meantime, or when a class that should have run has no results.

The tests need the adapter for `dotnet test` (VSTest), such as `xunit.runner.visualstudio`, `NUnit3TestAdapter` or `MSTest.TestAdapter`, and a target of .NET, not .NET Framework.
