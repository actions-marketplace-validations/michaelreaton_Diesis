-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Numbers
import Declaring
import ConLeche.Model.IndTier

/-!
No machine ever holds a constant whose type says that everything is true.
-/

namespace Machine
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w

/-- `∀ (p : Prop), p`. -/
def everything : Expr := .forallE (.sort .zero) (.bvar 0)

theorem everything_empty {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {x : V} : ¬x ∈ˢ eval M φ σ₀ ρ₀ everything := fun h =>
  not_mem_empty _ (app_mem_piV h (empty_mem_univ (V := V) 0))

/-- What con-leche's own check accepts has no such constant. That is con-leche's proof, asked for this type. -/
theorem accepted_nothing (V : Type w) [SetTheory V] {lim : Nat} {pins : List NatOpPinSet} {ds : List Declaration} {E : Env} (h : PureRun lim false pins ds Env.empty E) :
    ∀ c ∈ E.consts, c.toConstantVal.type ≠ everything := by
  intro c there is
  obtain ⟨M, -, -, m, -⟩ := pureRun_model (V := V) indTier h FoldInv.empty
  have distinct := (h.chain (ConLeche.Cached.PushChain.refl _)).2.2.1 List.nodup_nil
  have inside := (m.const_ty c.name c (find?_self_of_nodup distinct there) (List.replicate c.toConstantVal.levelParams.length 0) (by simp)).2
  rw [is] at inside
  exact everything_empty inside

/-- Tables that are not too many, put together, have the numbers of the functions that they were compared with. -/
theorem together {ts : List (Array (BitVec 32))} {fs : List (List Nat)} (short : Short ts) (same : Same ts fs) (few : ts.length * 1024 < 2 ^ 31) :
    (chain ts #[]).ifReturns fun numbers => numbers.size < 2 ^ 31 ∧ numbers.toList.map BitVec.toNat = fs.flatten := by
  refine Dotnet.Outcome.ifReturns_mono (chain_is ts short #[]) fun numbers is => ?_
  have is : natsOf numbers = allNats ts := by simpa [natsOf] using is
  refine ⟨?_, is.trans same.eq⟩
  have most := short_all ts short
  rw [← is] at most
  simp [natsOf] at most
  omega

/-- The numbers in the assembly are the program, and no others. -/
theorem numbers_are : Compiled.Diesis.Largo.CheckedProgram.Numbers.ifReturns fun numbers => numbers.size < 2 ^ 31 ∧ numbers.toList.map BitVec.toNat = words :=
  numbers_chain ▸ together tables_short tables_same (by decide +kernel)

/-- What a machine holds that was made in the only way that there is, whatever was asked of it then. -/
theorem checked_accepted {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m) : Good functionCodes m ∧ Accepted m := by
  have made := numbers_are
  revert h
  unfold Compiled.Diesis.Largo.Machine.Checked
  cases e : Compiled.Diesis.Largo.CheckedProgram.Numbers with
  | value numbers =>
    rw [e] at made
    obtain ⟨few, are⟩ := made
    exact fun h => h.accepted few (are ▸ run_words) program_is.symm
  | throws x => intro h; exact absurd h (Reachable.never fun m e => by cases e)
  | unfinished => intro h; exact absurd h (Reachable.never fun m e => by cases e)

/-- **A machine is made in the only way that there is. Whatever is then asked of it, in whatever order: what it holds as accepted is an environment of con-leche in which no constant has the type `∀ (p : Prop), p`,
and it was accepted declaration by declaration by con-leche's check, without axioms but the ones that this check knows.** -/
theorem no_machine_accepts_everything (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m) :
    ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), At m._values._nodes m._environment (enc E) ∧ PureRun limit false pins ds Env.empty E ∧ ∀ c ∈ E.consts, c.toConstantVal.type ≠ everything := by
  obtain ⟨_, E, pins, ds, a, r, _⟩ := checked_accepted h
  exact ⟨E, pins, ds, a, r, accepted_nothing V r⟩
end Machine
#print axioms Machine.no_machine_accepts_everything
