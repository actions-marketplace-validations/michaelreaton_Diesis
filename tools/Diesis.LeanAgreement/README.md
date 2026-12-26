# Files on which Diesis and Lean disagree

This program looks for them. It takes small declarations of every kind from an installed Lean (`Samples.lean`), changes
them, and asks both the `diesis` program and Lean's own kernel about each file.

```bash
dotnet run -c Release --project tools/Diesis.LeanAgreement -- --checker PATH/diesis --lean 4.37.1 --minutes 10
```

`--checker` is the program as it is shipped, built for that version of Lean. `--lean` is a version that `elan` has
installed, or the directory of a Lean. Nothing of Lean has to be built: `lean --run Judge.lean` asks the kernel, with
the two calls that `leanchecker --from-export` makes, and answers in milliseconds where a new process for each file
takes a tenth of a second.

The last line says what is new. The exit status is 0 for nothing, 1 for something, 64 for a wrong command and 70 if
one of the two programs does not accept the unchanged samples, because then nothing was compared. Each new difference is made small and kept in `lean-agreement/` as a file and a text that says how it was made. That comes after
the time given by `--minutes`, and takes a few minutes more if much is new.

With files at the end of the command, the program says what both answer about each, and why a difference is no news. So
the finds of one release can be asked again of the next. Keep the text beside the file: some reasons are read from it.

## What it tries

1. Every rule on every sample (`Rules.cs`, `FileText.cs`), first each on one sample, then each on the next:
   - each stated field of a declaration, changed in turn: other numbers, names, lists and flags, universe parameters
     with other names, terms that mean the same and are written differently, variables without a binder, and
     projections out of a type that is only being declared;
   - each name replaced everywhere by a name that a checker could take for something else, the anonymous one first;
   - each function that the kernel computes by itself with the body of another function, also under other names,
     called from a theorem and from a definition that decides by it;
   - functions that call the one before two, three or five times and take 2^30 steps or more without kept answers;
   - the text of the file: lines, keys and values that a JSON reader may or may not take.
2. Random changes, one to four at a time: one file in three from the beginning, and all of them once the rules are
   through. Each run makes others; `--seed` repeats one with one worker.

Ten minutes are not enough for all rules on a busy machine, and the last line says so. Those that found the worst faults
of earlier releases come first.

A new kind of declaration in Lean needs an example in `Samples.lean` and nothing else. The fields are those of the file.

The checker gets 20 seconds of processor time and 4 GB for a file. What needs more is reported: the files are small.

## When a difference is no news

`known-differences.tsv` lists what is on purpose, with the reason. Four more cases are found by looking at the file:

- Lean computes with `Nat.add` and its other built-ins without looking at what the file declares under that name.
- It looks for a constant in the whole file and not only in front.
- Up to 4.37 it adds its own four quotient constants, whatever the file says about them.
- Up to 4.37 it does not find all equal levels equal, such as `imax 1 u` and `u`. The tool writes the levels of the
  file shorter and asks again. If both accept it then, the difference came from there.

In the first three a refusal by Diesis is right, and only a refusal is excused. The last one excuses an acceptance, only
where Lean's reason is a type mismatch, and never for 4.38 or later. Every other acceptance of a file that Lean refuses is news.
