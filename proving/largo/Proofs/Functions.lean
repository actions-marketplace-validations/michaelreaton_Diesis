-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Program
import Gives
import ConLeche.Model.IndTier

/-!
# What the three functions of the program give

They are con-leche's check of a declaration, the reading of the pins, and the question whether a declaration is stored.
-/

namespace Machine
open ConLeche (Env Declaration ConstantInfo ConstantVal NatOpPinSet PureRun)
variable {P : List Code}

/-- The answers of nobody are right. -/
theorem silent_answers (ops : ConLeche.CheckerOps ConLeche.CheckM) : Answers silent ops := by constructor <;> intros <;> contradiction

theorem gives_check (hP : (fun i => P[i]?) = program) {pins : List NatOpPinSet} {env : Env} {tree v : Val} {t : Nat}
    (g : Gives P (.con t [enc pins, enc env, tree]) code_0 v) : v = enc (check pins env tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_0 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n pins env tree v g
theorem gives_readPins (hP : (fun i => P[i]?) = program) {tree v : Val} {t : Nat} (g : Gives P (.con t [tree]) code_1 v) : v = enc (readPins tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_1 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n tree v g

theorem ok_of_enc {ε α : Type} [Enc ε] [Enc α] {x : Except ε α} {w : Val} (h : Val.con 1 [w] = enc x) : ∃ a, x = .ok a ∧ w = enc a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by injection h with _ h; injection h⟩

/-- The tree of an environment in which there is nothing. -/
def Env0 : Val := .con 0 [.con 0 [], .con 0 []]
theorem env0 : Env0 = enc Env.empty := rfl

/-- The environment has what the declaration says. `sorryAx` is the one exception: con-leche accepts its declaration and stores nothing. -/
def Stored (E : Env) : Declaration → Prop
  | .axiomDecl val => val.name = ConLeche.sorryAxName ∨ ∃ c ∈ E.consts, c.toConstantVal = val
  | .defnDecl val value _ => ∃ hint, ConstantInfo.defnInfo val value hint ∈ E.consts
  | .thmDecl val _ => ∃ c ∈ E.consts, c.toConstantVal = val
  | .opaqueDecl val _ => ∃ c ∈ E.consts, c.toConstantVal = val
  | .indDecl block _ => ∀ b ∈ block, ∃ c ∈ E.consts, c.toConstantVal = b.toConstantVal
  | .quotDecl _ val => ∃ c ∈ E.consts, c.toConstantVal = val

theorem storesConstant_is {E : Env} {val : ConstantVal} (h : storesConstant E val = true) : ∃ c ∈ E.consts, c.toConstantVal = val := by
  unfold storesConstant at h
  split at h
  · rename_i c e; exact ⟨c, List.mem_of_find?_eq_some e, of_decide_eq_true h⟩
  · cases h
theorem storesConstants_is {E : Env} : ∀ {block : List ConstantInfo}, storesConstants E block = true → ∀ b ∈ block, ∃ c ∈ E.consts, c.toConstantVal = b.toConstantVal
  | [], _, _, there => nomatch there
  | c :: cs, h, b, there => by
    simp only [storesConstants, Bool.and_eq_true] at h
    rcases List.mem_cons.mp there with rfl | there
    · exact storesConstant_is h.1
    · exact storesConstants_is h.2 b there
theorem stores_is {E : Env} {d : Declaration} (h : stores E d = true) : Stored E d := by
  cases d with
  | axiomDecl val =>
    simp only [stores, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.imp id storesConstant_is
  | defnDecl val value hint =>
    simp only [stores, storesDefinition] at h
    split at h
    · rename_i val' value' hint' e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hint', List.mem_of_find?_eq_some e⟩
    · cases h
  | thmDecl val value => exact storesConstant_is h
  | opaqueDecl val value => exact storesConstant_is h
  | indDecl block n => exact storesConstants_is h
  | quotDecl kind val => exact storesConstant_is h

theorem gives_checkStored (hP : (fun i => P[i]?) = program) {env : Env} {tree v : Val} {t : Nat}
    (g : Gives P (.con t [enc env, tree]) code_2 v) : v = enc (checkStored env tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_2 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n env tree v g

end Machine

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

end Machine
