-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Reduce
open ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! Terms under binders: what holds with variables for the values holds for the function, too.
Only con-leche appears here, no number and no machine. -/

namespace Allegro
variable {env : Env}

/-- Closing again what was opened with a new variable. -/
theorem close_open {F : Nat} {ty : Expr} : ∀ (e : Expr) (k : Nat), fvarsBelow F e → e.looseBVarsBounded (k + 1) = true → (e.instantiate1 (.fvar F ty) k).abstract1 F k = e := by
  intro e
  induction e <;> intro k w b <;> simp_all [Expr.fvarsBelow, Expr.looseBVarsBounded, Expr.abstract1, Expr.instantiate1]
  case bvar i =>
    by_cases h : i = k
    · simp [h, abstract1]
    · have : ¬ i > k := by omega
      simp [h, this, abstract1]
  case fvar i t _ => omega

theorem ws_values {d : Nat} : ∀ {vs : List Expr} {e : Expr} (k : Nat), WS d e → (∀ v ∈ vs, WS d v) → WS d (e.instantiateList vs k)
  | [], _, _, w, _ => by rwa [instantiateList_nil]
  | v :: vs, e, k, w, h => by
    rw [instantiateList_cons]
    exact WS.instantiate1_gen (h v (by simp)) k (ws_values (k + 1) w fun x hx => h x (by simp [hx]))

theorem loose_values : ∀ {vs : List Expr} {e : Expr} (k : Nat), e.looseBVarsBounded (k + vs.length) = true → (∀ v ∈ vs, v.looseBVarsBounded 0 = true) → (e.instantiateList vs k).looseBVarsBounded k = true
  | [], _, _, w, _ => by rwa [instantiateList_nil]
  | v :: vs, e, k, w, h => by
    rw [instantiateList_cons]
    exact looseBVarsBounded_instantiate1_gen (h v (by simp)) (loose_values (k + 1) (looseBVarsBounded_mono (by simp; omega) w) fun x hx => h x (by simp [hx]))

/-- The type of a function, from the type of its body with a new variable. -/
theorem lambda_typed (wf : EnvWF env) {all : Bool} {ty b t : Expr} {vs : List Expr} {F : Nat}
    (wl : WS F (.lam ty b)) (wt : WS F (.forallE ty t)) (wv : ∀ v ∈ vs, WS F v) (closed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) (few : (Expr.forallE ty t).looseBVarsBounded vs.length = true)
    (dom : all = true → ∃ s u, Infer env .full F (ty.instantiateList vs) s ∧ Red env F s (.sort u))
    (body : Infer env (grade all) (F + 1) (b.instantiateList (.fvar F (ty.instantiateList vs) :: vs)) (t.instantiateList (.fvar F (ty.instantiateList vs) :: vs)))
    {d : Nat} (h : F ≤ d) : Infer env (grade all) d ((Expr.lam ty b).instantiateList vs) ((Expr.forallE ty t).instantiateList vs) := by
  refine infer_deeper wf h ?_ (ws_values 0 wl wv)
  simp only [instantiateList]
  rw [instantiateList_cons, instantiateList_cons] at body
  have c : ((t.instantiateList vs 1).instantiate1 (.fvar F (ty.instantiateList vs))).abstract1 F = t.instantiateList vs 1 :=
    close_open _ 0 (ws_values 1 wt.2 wv).fvarsBelow (loose_values 1 (by simp only [looseBVarsBounded, Bool.and_eq_true] at few; rw [Nat.add_comm]; exact few.2) closed)
  rw [← c]
  cases all with
  | false => exact .lam (s := .bvar 0) (u := .zero) nofun nofun body
  | true =>
    obtain ⟨s, u, i, r⟩ := dom rfl
    exact .lam (fun _ => i) (fun _ => r) body

/-- The sort of a type of functions. -/
theorem forall_typed (wf : EnvWF env) {all : Bool} {ty b : Expr} {vs : List Expr} {F : Nat} {u v : Level}
    (wl : WS F (.forallE ty b)) (wv : ∀ v ∈ vs, WS F v)
    (dom : ∃ s, Infer env (grade all) F (ty.instantiateList vs) s ∧ Red env F s (.sort u))
    (body : ∃ s, Infer env (grade all) (F + 1) (b.instantiateList (.fvar F (ty.instantiateList vs) :: vs)) s ∧ Red env (F + 1) s (.sort v))
    {d : Nat} (h : F ≤ d) : Infer env (grade all) d ((Expr.forallE ty b).instantiateList vs) (.sort (.imax u v)) := by
  refine infer_deeper wf h ?_ (ws_values 0 wl wv)
  simp only [instantiateList]
  rw [instantiateList_cons] at body
  obtain ⟨s, i, r⟩ := dom
  obtain ⟨s', i', r'⟩ := body
  exact .forallE i r i' r'

/-- What a new variable needs. -/
theorem new_values {F : Nat} {ty : Expr} {vs : List Expr} (wt : WS F ty) (wv : ∀ v ∈ vs, WS F v) : ∀ v ∈ Expr.fvar F (ty.instantiateList vs) :: vs, WS (F + 1) v := by
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact fresh (ws_values 0 wt wv)
  · exact up (wv v hv)
end Allegro
