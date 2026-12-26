# Four proofs about Diesis itself

Diesis checks proofs, and it is a C# program. So a few of its own calculations are proved here, for every input, with [the framework of this folder](../README.md). The tests compare each proof with the
`Diesis.Core.dll` that they have loaded.

**This does not prove Diesis correct.** It covers four small calculations and nothing else. [What it does not say](#what-it-does-not-say) is below.

```bash
dotnet test proving/kernel -c Release
```

## What is proved

| Claim | Why it matters here | Theorem | Lines |
|---|---|---|---:|
| **Different questions have different keys.** The kernel remembers which two things it has found equal, by one number of 64 bits for both. Two questions have the same number only if they ask about the same two things. For values the order does not matter, for terms it does | With one key for two questions, an answer about one pair would be taken for another, and a false proof could be accepted | `equality_keys_are_exact`: `ValueStore.ConversionKey`, `TypeChecker.EqualityKey` | 11 |
| **A prepared calculation is used again for its own term only.** Its key is the same only for the same term below the same number of binders (the last byte of the level). No key is the number that marks an empty place | Below another number of binders the same term can mean something else | `plan_keys_are_exact`: `ValueChecker.PlanKey` | 17 |
| **From a term to its number and back is the same term.** Terms have the numbers 0, 3, 6 and so on. The way back multiplies by 2,863,311,531 and lets it overflow, in place of a division by 3. The first number from a place on is the nearest one, and if there is none the method throws | A wrong number is another term | `term_numbers_are_exact`: `TermNodes.Nth`, `Before`, `From` | 18 |
| **Each variable gets its own name.** To find terms that differ only in their variables, the kernel names each variable by its order in the term. For at most 32 variables, bit *k* of the result says whether the *k*-th one is in the subset, and no other bit is set | Two variables with one name would make different terms look alike | `ranks_name_the_variables`: `ValueChecker.RanksPortable`, a loop | 97 |

[KernelProofs.lean](Proofs/KernelProofs.lean) has about 260 lines with everything, helpers included. [ProofTests.cs](ProofTests.cs) has the exact statements.

The limits in the theorems are real. With 33 variables `RanksPortable` gives a wrong answer, and Lean proves that too: the last one gets the bit of the first. The kernel calls it with at most 31.

## Lean checks them too

A faulty Diesis could accept a false proof about itself, so Diesis must not be the only judge here. This command reads the methods out of the compiled kernel again, compares them with
[Compiled.lean](Proofs/Compiled.lean), and has **Lean's own kernel** check the proofs. No kernel of Diesis has a say in it:

```bash
bash proving/kernel/lean.sh check
```

It needs [elan](https://lean-lang.org/install). It also fails if a proof has a gap or rests on more than Lean's three axioms.

## What the samples ask, and what they miss

[SampleTests.cs](SampleTests.cs) asks the same of samples, and stands beside the proofs. In the tests of Diesis itself, which all stay, `A_step_is_one_term` asks for the numbers of 100,000 terms and
`Portable_ranks_match_a_direct_count` for 20,000 pairs of sets. `Heads_and_conversions_are_found_at_doubled_places` looks up 5,000 answers by their keys. Others ask whether a kept equality is found again. None compares the keys of two questions with each other.

We planted faults in a copy of these methods, compiled it, and asked the proofs and the samples:

| Change | Proof | Samples |
|---|---|---|
| key of a pair: shift by 31 in place of 32 | refused | (0, 2147483649) has the key of (1, 1) |
| key of a pair: the order is not looked at | refused | (0, 1) and (1, 0) have two keys |
| key of a pair: the second case forgets the shift | refused | (0, 1) has the key of (1, 1) |
| key of a pair of terms: the second number is read with a sign | refused | (1, 2147483648) has the key of another pair |
| plan key: shift by 31 | refused | (2147483648, 0) has the key of (0, 1) |
| plan key: 7 bits of the level in place of 8 | refused | level 128 has the key of level 0 |
| number of a term: factor 2,863,311,530 | refused | term 1 comes back as 4294967294 |
| first number from a place on: 3 added in place of 2 | refused | throws for a place that has one |
| the same without the check for an overflow | refused | nothing is thrown for 2147483647 |
| ranks: a bit outside the term is counted | refused | 8191 in place of 8125 |
| ranks: only the hits are counted | refused | 2047 in place of 8125 |
| **ranks: the loop ends after 31 variables** | refused | **all green** |
| a right change: `+` and a sign in the key of terms, which still keeps all pairs apart | refused | green |
| a right change: more bits of the level in the plan key, which only finds less again | refused | green |

"Refused" means that the test fails and names the method and what differs. Then somebody has to prove the new code. We tried that with each of these too: the old proof does not go through for any of them.
The samples miss the fault that shows with exactly 32 variables. No call of the kernel has so many today. The two right changes show the price: a proof knows only the code that it is about.

## What it costs

Measured on 32 processors of a machine with much other work on it, Release builds:

| | The four proofs | The four sample tests |
|---|---:|---:|
| your machine, from the second run on | 2 to 3 s | 0.3 to 0.6 s |
| your machine, the first run with a new proof file | 11 to 13 s | the same |
| a build server, every run | 15 to 25 s | the same |
| Lean itself, `lean.sh check` | 25 s | |

Nearly all of it is the first proof of a run, for which the kernels read and check the file. Each further one takes 0.1 to 0.6 s. The three tests of Diesis itself that are named above take 0.04 to 0.4 s each.

This does not save time. It answers for every input, and the samples do not.

## What it does not say

- **It is about these methods, and not about their use.** That the kernel asks for a key with the right two numbers, or compares the whole key, is not proved.
- **The translation from compiled code to Lean is [tested and not proved](../docs/compiled-code.md#what-you-trust)**, and Lean's own check rests on it as well.
- **The fast ways of the processor are not in it.** On most x64 processors one instruction (`pext`) does what `RanksPortable` does. There is no model of it, and `Portable_ranks_match_a_direct_count` compares the two by samples.
  The same goes for the reading of eight digits at once.
- **It is about the kernel that is released**, in its builds for all four versions of Lean, on .NET 10 and .NET 11. These methods have the same compiled code in all of them.

## After a change of one of these methods

`bash proving/kernel/lean.sh remake` reads the methods again, builds the proofs with each of the four versions of Lean, and has both kernels of Diesis check them. It prints the statements and their fingerprints. A
kernel reads only the exports of its own version of Lean, so there are four files `Proofs/proofs-VERSION.ndjson.gz`.
