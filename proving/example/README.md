# Tests that rest on proofs

Two small test projects with proofs about C# methods, for every input. How to do this in a project of your own is in [your first proof](../docs/first-proof.md). What a proof about compiled code
means, and what you trust when you rely on one, is in [docs/compiled-code.md](../docs/compiled-code.md).

```bash
cd proving/example
dotnet test Shop.Tests -c Release
dotnet test Calendar.Tests -c Release
```

No Lean is needed for that. Both kernels of Diesis check the proof file in the first run, and the first kernel alone in later ones. On a build server, where `CI` is `true`, both do it in every run, and no old
test may run in place of a proof.

| File | What it is |
|---|---|
| `Shop/*.cs` | The methods: arithmetic, bits, loops, arrays, and three objects: one with a rule that has to hold after every call, one that keeps a total up to date, and one that does so with a list and `decimal` |
| `Shop.Tests/ManyInputs.cs` | The old tests, with up to five million inputs each. Which methods they call is compared with what the theorems are about |
| `Shop.Tests/ShopTests.cs` | One test for each proof. It says what is proved, about which method, and which old test runs if the method has changed |
| `Shop.Tests/Proofs/ShopProofs.lean` | The proofs, written by hand |
| `Shop.Tests/Proofs/Compiled.lean` | The models of the methods, written by `diesis --model` |
| `Shop.Tests/Proofs/proofs.ndjson.gz` | What the tests read, written by `diesis --prove` |
| `Shop.Tests/Proofs`, the other files | The library, and what makes the folder a Lean project. Diesis writes them too |
| `Calendar.Tests` | `Year`, `Month` and `Day` of .NET's own `DateTime`, for every moment: [the calendar](../docs/calendar.md) |

In a project of your own there is a package reference to `Diesis.Proving` in the place of the project reference and the import at the end of `Shop.Tests.csproj`.

## See what is proved

```sh
DIESIS_PROOFS_REPORT=$PWD/proofs dotnet test Shop.Tests -c Release
diesis --proved proofs Shop.Tests/bin/Release/net11.0/Shop.dll
```

This run also executes the old tests, to measure them. The answer names the two methods of `Shop` about which no theorem says anything.

## See a proof notice a change

Write `>` in place of `>=` or `<` in place of `<=` in one of the methods, or `sum / 2` in place of `>> 1` in `Bits.Midpoint`, and run the tests. The test for
the method runs the old test, and `dotnet test` ends with a warning, also if the old test passes:

```text
warning DIESIS001: NOT PROVED: Shop.clamp_moves_into_the_range is not proved for this code, and the old test ran instead, in A_price_is_moved_into_its_range. …
```

With `CI=true` before the command the test fails and names what differs.

## Make the proofs again

```sh
dotnet build Shop -c Release
diesis --model Shop/bin/Release/net11.0/Shop.dll --out Shop.Tests/Proofs   # the models that are there, from the code of today
diesis --prove Shop.Tests/Proofs
```

This needs [elan](https://lean-lang.org/install), which fetches Lean 4.36.0 by itself. That is the version that `Diesis.Proving` checks without a suffix in its name.
