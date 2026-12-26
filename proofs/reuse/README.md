# When may the check of one application answer for another?

Diesis often meets the same application under other variables: `f x (g x)` was checked, and now
`f y (g y)` is asked for. If one is the other with its variables renamed, the kernel takes over the
answer instead of checking again
([`ValueChecker.Renamed.cs`](../../src/Diesis.Core/ValueChecker.Renamed.cs)). A mistake in that
rule could let a false proof through. So the rule is proved here, in Lean.

**What is proved.** In a small dependently typed calculus: if the known application was checked and the
kernel's comparison says yes, the new application has a type too, and where the kernel keeps the known
type, it is that one. The theorem is `Reuse.reuse_sound` in [`Rule.lean`](Rule.lean). It speaks of the
comparison as the kernel makes it, with its test of age and its limited search.

**What is not proved.** This is a proof of one rule in a model. It is not a proof that Diesis is correct.

- That the C# code does what the model does was found by reading, not proved.
- Values are terms in the model. Evaluation and the tables of earlier results are left out.
- Inductive types, recursors, projections, quotients and literals enter only as further computation
  rules, with the assumption that such a rule does not look at which variable it meets. Eta for
  structures is left out.
- The rule needs terms without free variables of their own, and does not look at that itself. The
  kernel refuses a declaration that has one, and
  [tests](../../tests/Diesis.Tests/DeclaredFreeVariableTests.cs) hold every way in to it.

## May the comparison leave proofs out?

When two applications of one constant are compared, the kernel does not look at an argument that is a
proof by the constant's written type. `Reuse.skipped_sound` in [`Skipped.lean`](Skipped.lean) proves
for the same calculus that the two applications are then equal by its rules, which chain equalities
and hold any two proofs of a proposition equal. Lean's own comparison does not chain them, so it can
refuse such a pair ([design.md](../../docs/design.md) has the known case). The limits named above hold
here too.

Does Lean's comparison find these pairs, if no rule looks into a proof? `Reuse.places_found` in
[`Places.lean`](Places.lean) proves it for one fragment, for any search that compares constants by
their arguments, binders by their parts and proofs by their inferred types, and chains nothing. In the
fragment the written types up to the last argument are made of sorts, bound variables, binders and
constants applied to arguments, where the constants do not compute, and the type inferred for a proof
that was left out is the written one. `Reuse.needs_written` shows that the last condition is
needed. For all other types it is believed and not proved.

## May it leave out what a projection function does not read?

A projection function takes the parameters of a structure and the structure, and gives one field. When
two calls of it are compared, the kernel does not look at the parameters. `Reuse.unread_sound` in
[`Unread.lean`](Unread.lean) proves that the two calls are then equal, whatever the parameters are and
whatever types they have, **if each call has all the arguments the function takes to unfold**.
`Reuse.needs_enough` is a call with one argument less where the rule goes wrong: two well-typed calls
that agree as soon as they get their last argument and are not equal before.

`Reuse.unread_then_proofs` is the rule together with the one above, for arguments that follow the
structure. It assumes two facts that hold in the theory of Lean and are not proved for this calculus:
equal terms have equal types, and equal function types have equal domains.

The code tests that there are enough arguments, that the structures are equal, and that a place is among
the first 64. That the body of the function reads the structure alone is what makes it a projection
function when its definition is decoded. That values are closed was found by reading.

## May an answer that was kept be given again?

The kernel keeps types, reducts and values, and gives them again when the same term comes back. What an
answer rests on is what was looked up to find it. `Reuse.Asks.kept` in [`Kept.lean`](Kept.lean) proves that
the answer holds as long as each of these things is as it was. `Reuse.Asks.kept_widest` proves that no
weaker test will do for a checker that knows only what was read and what came out: once one thing has
changed, there is a computation with the same record and another answer.

For the constants of an environment it is enough to compare the highest place that was read with the places that are
visible now (`Reuse.kept_visible`). The kernel did so up to version 1.7, and does it still in the build for its
tests (`-p:DiesisPlaces=true`). `absent_matters`, `place_matters` and `withdrawal_matters` are examples
that go wrong without the test for a missing constant, for the place, and for a constant that was taken out
again. Two theorems say when the place needs no test, and the kernel now rests on them: in file order (`Reuse.kept_in_order`), and in any
order if each declaration names earlier constants only (`Reuse.kept_any_place`). `earlier_matters` shows
that this condition is needed.

## What does the check of a term settle for its values?

`Reuse.levels_exact` in [`Checked.lean`](Checked.lean): a type found under one list of universe parameters holds
under another if and only if the term names parameters of that list only, as long as the context and the type do.
This is the test the kernel makes before it takes a type over. `Reuse.count_idle`: whatever is evaluated from a term with a type, each constant in
it has the number of levels it declares. `unchecked_counts` is a term without a type where this fails.

## May two terms have one number?

The kernel gives terms that differ only in an order-keeping renaming of their free variables one number, and keeps
one value for both when they capture the same values
([`ShapeNumbers.cs`](../../src/Diesis.Core/ShapeNumbers.cs)). In [`Shapes.lean`](Shapes.lean),
`Reuse.shape_sound` proves that the two are then the same term, and `Reuse.shape_widest` that two terms with
different shapes differ under some values, although they capture the same ones. `app_shape`, `lam_shape` and
`pi_shape` prove that the parts and the ranks of their variables decide it, which is what the code compares.
`ranks_needed` and `bound_needed` are examples that go wrong without the ranks, or without the bound variable.

## The files

| File | Content |
|---|---|
| [`Calculus.lean`](Calculus.lean) | Terms, universe levels, conversion and typing. Transitivity, eta and irrelevance of proofs are switches, and the proof holds for every setting |
| [`Renaming.lean`](Renaming.lean) | A judgment stays one when variables are replaced by terms of their types, or universe parameters by levels |
| [`Rule.lean`](Rule.lean) | The kernel's comparison, `reuse_sound`, and a wider rule that is sound as well |
| [`Skipped.lean`](Skipped.lean) | `skipped_sound`: arguments that are proofs may be left out of a comparison |
| [`Places.lean`](Places.lean) | `places_found`: in one fragment, a search that chains nothing finds equal what was left out |
| [`Unread.lean`](Unread.lean) | `unread_sound`: what a projection function does not read may be left out, and `needs_enough`: not with an argument missing |
| [`Kept.lean`](Kept.lean) | `Asks.kept` and `Asks.kept_widest`: when an answer that was kept holds, and which tests are idle in which order |
| [`Checked.lean`](Checked.lean) | `levels_exact` and `count_idle`: what the check of a term settles for all its values |
| [`Shapes.lean`](Shapes.lean) | `shape_sound` and `shape_widest`: terms that are equal up to an order-keeping renaming |
| [`Needed.lean`](Needed.lean) | For most conditions of the rule an example that goes wrong without it, and three that could go |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The project uses no library.

```sh
cd proofs/reuse
lake build
```

`#print axioms` for `Reuse.reuse_sound`, `Reuse.skipped_sound`, `Reuse.unread_sound`, `Reuse.Asks.kept`,
`Reuse.count_idle` and `Reuse.shape_sound` names no axiom but Lean's three standard ones. Every change of this repository also has the proofs checked by Diesis, with [its own GitHub Action](../../docs/github-action.md).
