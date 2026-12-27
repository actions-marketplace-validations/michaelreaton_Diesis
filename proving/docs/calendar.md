# Every date, and not a sample

A `DateTime` can have 3,155,378,976,000,000,000 moments, about 3 · 10^18. .NET finds the date with a few divisions, and with multiplications by numbers such as 2,939,745. Is that the calendar?

**It is, for all of them.** That is proved for `Year`, `Month` and `Day` in the compiled code of .NET 11.0.0. The proof compares them with a rule that you can read:

```lean
def daysIn (year month : Nat) : Nat :=
  if month = 2 then
    if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 29 else 28
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

def Date.next (d : Date) : Date :=
  if d.day < daysIn d.year d.month then ⟨d.year, d.month, d.day + 1⟩
  else if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩
```

It begins with 1 January of the year 1 and goes on day by day. [Calendar.Tests](../example/Calendar.Tests) is a test project with this proof. It asks about the runtime that runs the test:

```bash
cd proving/example
dotnet test Calendar.Tests -c Release
```

## The fault that no test saw

We planted fourteen changes in a copy of these methods. Four tests stood against them: every midnight, the last moment of every day, a million random moments, and the smallest and largest value.

| Change | Tests | Proof |
|---|---|---|
| the two bits for "local" and "UTC" are taken off wrongly | **all green** | refused |
| eleven other faults | found by at least one of the four | refused |
| two changes that are right | green | refused, until the proof was adapted |

The first one is wrong only in the hour that comes twice when summer time ends. .NET marks it with a value that no public constructor makes. Whoever knows that can write a test for it. The proof is about
every value and needs no such knowledge. Another of the faults was wrong only in the last moments before midnight, and a test of every day saw nothing.

The changes are ours, made after the proof. They are examples, and no sample of the faults that people make.

## What it does not do

- **It does not know right from wrong**, only proved from not proved. A right change needs a new proof.
- **It is slow for what it is.** Every midnight can be tried in a fraction of a second, the proof takes [6 s, and about 25 s on a build server](compiled-code.md#what-it-costs). It answers for all other moments too.
- **It is about these three properties**, and not about how `new DateTime(2026, 12, 26)` or `DateTime.UtcNow` get their moment. The first of them has a model, as `AddMonths`, `DaysInMonth` and `IsLeapYear` have, but nobody has proved anything about it here.
- **It holds for the runtime that it finds.** If an update of .NET brings other code for these methods, the test fails until somebody has proved that code. No old test stands in here.
- **You trust our translation** of compiled code to Lean, which is tested and not proved, and [the rest of the list](compiled-code.md#what-you-trust).

## How the proof goes

It is about 400 lines of Lean in [Proofs](../example/Calendar.Tests/Proofs). `Rule.lean` and `Claim.lean` say what is proved, and are all that a reader has to believe. `Steps.lean` counts years from March, as
the code does, so that the leap day is the last day of a year. `Years.lean` and `Dates.lean` show that this way gives the same date as the rule, and `Code.lean` that the code goes this way. To make it again:

```bash
runtime="$(dirname "$(dotnet --list-runtimes | sed -n 's/^Microsoft.NETCore.App 11.0.0 \[\(.*\)\]$/\1\/11.0.0\/x/p')")"
diesis --model "$runtime/System.Private.CoreLib.dll" System.DateTime.get_Year System.DateTime.get_Month System.DateTime.get_Day --out Calendar.Tests/Proofs
diesis --prove Calendar.Tests/Proofs
```

The methods are from [dotnet/runtime](https://github.com/dotnet/runtime), version 11.0.0, which is under the MIT licence: Copyright (c) .NET Foundation and Contributors. [Its text](../example/Calendar.Tests/Proofs/DOTNET-LICENSE.txt)
is beside the models. The .NET project has no part in this.
