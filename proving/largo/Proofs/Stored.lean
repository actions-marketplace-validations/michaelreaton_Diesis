-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Reached

/-!
# What an `Acceptance` says

No rules and no interpreter ever hold a constant whose type says that everything is true, and an `Acceptance` is there only if every one of its declarations is stored.
-/
open Dotnet

namespace Allegro
open Machine (At enc limit Stored requireStored_is everything)
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
universe w

/-- **Rules and their interpreter are made in the only way that there is. Whatever is then asked of them, in whatever order and with whatever numbers: what the interpreter holds as accepted is an environment that con-leche's check has accepted, declaration by declaration,
without axioms but the ones that this check knows. For a theorem, a definition or an opaque constant its questions about types may have been answered by derivations in con-leche's rules. No constant in this environment has the type `∀ (p : Prop), p`.** -/
theorem nobody_accepts_everything (V : Type w) [SetTheory V] {j : M} (h : Reachable j) :
    ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), At j._largo._runner._trees j._largo._environment (enc E) ∧ MixedRun limit pins ds E ∧ ∀ c ∈ E.consts, c.toConstantVal.type ≠ everything := by
  obtain ⟨E, h⟩ := reached h
  obtain ⟨pins, ds, run, _⟩ := h.run
  exact ⟨E, pins, ds, h.environment, run, run.nothing V⟩

/-- **There is only one way to an `Acceptance`, and this is what one says.** It is made of rules that were made in the only way that there is, whatever else was asked of them before.
Then their interpreter holds an environment as above, in which no constant has the type `∀ (p : Prop), p`. And each of the declarations is stored in it. -/
theorem accepted_is_stored (V : Type w) [SetTheory V] {j : M} (h : Reachable j) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of j declarations).ifReturns fun a => a.1.Declarations.toNat = declarations.size ∧
      ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), At a.2._largo._runner._trees a.2._largo._environment (enc E) ∧ MixedRun limit pins ds E ∧ (∀ c ∈ E.consts, c.toConstantVal.type ≠ everything) ∧
        ∀ i < declarations.size, ∃ d : Declaration, At a.2._largo._runner._trees (declarations.getD i 0#32) (enc d) ∧ Stored E d := by
  obtain ⟨E, h⟩ := reached h
  obtain ⟨pins, ds, run, _⟩ := h.run
  unfold Compiled.Diesis.Largo.Acceptance.Of Compiled.Diesis.Rules.Rules.RequireStored
  simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (requireStored_is h.largo h.environment declarations few) fun k ⟨⟨_, grows⟩, all⟩ => ?_
  exact ⟨by simp [Compiled.Diesis.Largo.Acceptance.new]; omega, E, pins, ds, by simp only [grows.environment]; exact h.environment.grow grows.values, run, run.nothing V, all⟩

/-- So none of the theorems among the declarations says `∀ (p : Prop), p`. -/
theorem no_accepted_theorem_says_everything (V : Type w) [SetTheory V] {j : M} (h : Reachable j) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of j declarations).ifReturns fun a =>
      ∀ i < declarations.size, ∀ (val : ConstantVal) (value : ConLeche.Expr), At a.2._largo._runner._trees (declarations.getD i 0#32) (enc (Declaration.thmDecl val value)) → val.type ≠ everything := by
  refine Outcome.ifReturns_mono (accepted_is_stored V h declarations few) fun _ ⟨_, E, _, _, _, _, nothing, all⟩ i hi val value there => ?_
  obtain ⟨d, at', stored⟩ := all i hi
  cases Machine.enc_inj.mp (at'.same there)
  obtain ⟨c, inside, rfl⟩ := stored
  exact nothing c inside
end Allegro
#print axioms Allegro.nobody_accepts_everything
#print axioms Allegro.accepted_is_stored
#print axioms Allegro.no_accepted_theorem_says_everything
