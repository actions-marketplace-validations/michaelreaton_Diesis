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

## The files

| File | Content |
|---|---|
| [`Calculus.lean`](Calculus.lean) | Terms, universe levels, conversion and typing. Transitivity, eta and irrelevance of proofs are switches, and the proof holds for every setting |
| [`Renaming.lean`](Renaming.lean) | A judgment stays one when variables are replaced by terms of their types, or universe parameters by levels |
| [`Rule.lean`](Rule.lean) | The kernel's comparison, `reuse_sound`, and a wider rule that is sound as well |
| [`Skipped.lean`](Skipped.lean) | `skipped_sound`: arguments that are proofs may be left out of a comparison |
| [`Places.lean`](Places.lean) | `places_found`: in one fragment, a search that chains nothing finds equal what was left out |
| [`Needed.lean`](Needed.lean) | For most conditions of the rule an example that goes wrong without it, and three that could go |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The project uses no library.

```sh
cd proofs/reuse
lake build
```

`#print axioms` for `Reuse.reuse_sound` and `Reuse.skipped_sound` names Lean's three standard axioms
and nothing else. Every change of this repository also has the proofs checked by Diesis, with [its own GitHub Action](../../docs/github-action.md).
