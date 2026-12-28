-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Loaded
import Reachable

/-!
# What an `Acceptance` says

No machine ever holds a constant whose type says that everything is true, and an `Acceptance` is there only if every one of its declarations is stored.
-/
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

namespace Machine
open Loop
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- The numbers that the machine runs. -/
noncomputable def numbers : Nat → Option Nat := fun q => (before :: functionWords).flatten[q]?

theorem few_values : ∀ (f n : Nat), Machine.valueCounts[f]? = some n → n < 256 := by
  have all : Machine.valueCounts.all (fun n => Nat.blt n 256) = true := by decide +kernel
  intro f n e
  have := List.all_eq_true.mp all n (List.mem_of_getElem? e)
  simpa [Nat.blt_eq] using this

/-- A new machine has the program and the constants of the assembly, and it has accepted nothing. -/
theorem checked_right : Compiled.Diesis.Largo.Machine.Checked.ifReturns fun m => Right numbers constants functionCodes m ∧ Accepted m := by
  unfold Compiled.Diesis.Largo.Machine.Checked Compiled.Diesis.Largo.Machine.new
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono Machine.code_are fun code ⟨s1, e1⟩ => ?_
  refine Outcome.ifReturns_mono Machine.starts_are fun starts ⟨s2, e2⟩ => ?_
  refine Outcome.ifReturns_mono Machine.counts_are fun counts ⟨s3, e3⟩ => ?_
  refine Outcome.ifReturns_mono Machine.remembered_short fun remembered s4 => ?_
  refine Outcome.ifReturns_mono Machine.steps_are fun steps ⟨s5, e5⟩ => ?_
  refine Outcome.ifReturns_mono (new_ok (K := constants) (D := Does functionCodes) s1 s2 s4 s3 s5 ?_ ?_ ?_) ?_
  · rw [e3]; exact few_values
  · rw [e2, e3]; exact Machine.placed.program rfl e1
  · rw [e5]; exact Machine.constants_are
  rintro r ⟨fixed, tables⟩
  rw [e1] at fixed
  simp only [Runner.Tree, Runner.Tree2, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (tree_ok tables.trees (vs := []) (start := 0#32) (by intro j h; simp at h) rfl (by decide)) fun x ⟨_, _, a⟩ => ?_
  refine Outcome.ifReturns_mono (tree2_ok a.good a.is a.is) fun y ⟨_, b⟩ => ?_
  refine ⟨⟨fixed.of_same rfl rfl rfl, tables.with b.good (a.grows.trans b.grows), ?_⟩, Env.empty, [], [], b.is, .nil _, fun h => absurd rfl h, fun _ => rfl⟩
  rintro i _ ⟨w, e, bit⟩
  rw [Array.getElem?_replicate] at e
  split at e
  · cases e; simp at bit
  · cases e

universe w

/-- **A machine is made in the only way that there is. Whatever is then asked of it, in whatever order: what it holds as accepted is an environment of con-leche in which no constant has the type `∀ (p : Prop), p`,
and it was accepted declaration by declaration by con-leche's check, without axioms but the ones that this check knows.** -/
theorem no_machine_accepts_everything (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m) :
    ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), Is m._runner._trees (enc E) m._environment ∧ PureRun Machine.limit false pins ds Env.empty E ∧ ∀ c ∈ E.consts, c.toConstantVal.type ≠ everything := by
  obtain ⟨_, E, pins, ds, a, r, _⟩ := h.right Machine.program_is.symm checked_right
  exact ⟨E, pins, ds, a, r, Machine.accepted_nothing V r⟩

/-- **There is only one way to an `Acceptance`, and this is what one says.** It is made of a machine that was made in the only way that there is, whatever else was asked of it before.
Then the machine holds an environment that con-leche's check has accepted, declaration by declaration, without axioms but the ones that this check knows. No constant in it has the type `∀ (p : Prop), p`.
And each of the declarations is stored in this environment. -/
theorem accepted_is_stored (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of m declarations).ifReturns fun a => a.1.Declarations.toNat = declarations.size ∧
      ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), Is a.2._runner._trees (enc E) a.2._environment ∧ PureRun Machine.limit false pins ds Env.empty E ∧
        (∀ c ∈ E.consts, c.toConstantVal.type ≠ everything) ∧
        ∀ i < declarations.size, ∃ d : Declaration, Is a.2._runner._trees (enc d) (declarations.getD i 0#32) ∧ Machine.Stored E d := by
  obtain ⟨right, E, pins, ds, a, r, _⟩ := h.right Machine.program_is.symm checked_right
  simp only [Compiled.Diesis.Largo.Acceptance.Of, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (requireStored_right right Machine.program_is.symm a declarations few) fun k ⟨keeps, all⟩ => ?_
  exact ⟨toNat_ofNat (by omega), E, pins, ds, by rw [keeps.environment]; exact keeps.grows.is a, r, Machine.accepted_nothing V r, all⟩

/-- So none of the theorems among the declarations says `∀ (p : Prop), p`. -/
theorem no_accepted_theorem_says_everything (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of m declarations).ifReturns fun a =>
      ∀ i < declarations.size, ∀ (val : ConstantVal) (value : ConLeche.Expr), Is a.2._runner._trees (enc (Declaration.thmDecl val value)) (declarations.getD i 0#32) → val.type ≠ everything := by
  refine Outcome.ifReturns_mono (accepted_is_stored V h declarations few) fun _ ⟨_, E, _, _, _, _, nothing, all⟩ i hi val value there => ?_
  obtain ⟨d, at', stored⟩ := all i hi
  cases Machine.enc_inj.mp (at'.same there)
  obtain ⟨c, inside, rfl⟩ := stored
  exact nothing c inside
end Machine
#print axioms Machine.no_machine_accepts_everything
#print axioms Machine.accepted_is_stored
#print axioms Machine.no_accepted_theorem_says_everything
