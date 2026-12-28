-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Bytecode

/-! What `expr` and `into` accept runs like the program. -/
namespace Machine
variable {C : Nat → Option Nat} {K : List Val} {P : List Code}

mutual
theorem Val.same_ok : ∀ {a b : Val}, a.same b = true → a = b
  | .num a, .num b, h => by simp [Val.same] at h; rw [h]
  | .con t as, .con s bs, h => by simp [Val.same] at h; rw [h.1, Val.sames_ok h.2]
  | .num _, .con _ _, h | .con _ _, .num _, h => by simp [Val.same] at h
theorem Val.sames_ok : ∀ {a b : List Val}, Val.sames a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by simp [Val.sames] at h; rw [Val.same_ok h.1, Val.sames_ok h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.sames] at h
end

/-- The instruction at `q` is this one, so the other ways to go on are out. -/
macro "only_way" a:ident : tactic => `(tactic| (first | (exfalso; have := $a; simp_all; done) | skip))

section
variable {q : Nat} {l : List Val} {w : Val}
theorem Rest.of_make (h : Rest C K (Does P) q l w) {t n} (a : C q = some 0) (b : C (q + 1) = some t) (c : C (q + 2) = some n) :
    ∃ vs, Opds C K l (q + 3) n vs ∧ Rest C K (Does P) (q + 3 + n) (l ++ [.con t vs]) w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_call (h : Rest C K (Does P) q l w) {f n} (a : C q = some 1) (b : C (q + 1) = some f) (c : C (q + 2) = some n) :
    ∃ vs v, Opds C K l (q + 3) n vs ∧ Does P f vs v ∧ Rest C K (Does P) (q + 3 + n) (l ++ [v]) w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_last (h : Rest C K (Does P) q l w) {f n} (a : C q = some 2) (b : C (q + 1) = some f) (c : C (q + 2) = some n) :
    ∃ vs, Opds C K l (q + 3) n vs ∧ Does P f vs w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_ret (h : Rest C K (Does P) q l w) {x} (a : C q = some 3) (b : C (q + 1) = some x) : Opd K l x w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_choose (h : Rest C K (Does P) q l w) {x n} (a : C q = some 4) (b : C (q + 1) = some x) (c : C (q + 2) = some n) :
    ∃ t vs to, Opd K l x (.con t vs) ∧ t < n ∧ C (q + 3 + 2 * t) = some to ∧ C (q + 4 + 2 * t) = some vs.length ∧ Rest C K (Does P) to (l ++ vs) w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_if (h : Rest C K (Does P) q l w) {x to} (a : C q = some 6) (b : C (q + 1) = some x) (c : C (q + 2) = some to) :
    (Opd K l x (.num 0) ∧ Rest C K (Does P) (q + 3) l w) ∨ ∃ v, Opd K l x v ∧ v ≠ .num 0 ∧ Rest C K (Does P) to l w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_before (h : Rest C K (Does P) q l w) {x} (a : C q = some 7) (b : C (q + 1) = some x) :
    ∃ m, Opd K l x (.num (m + 1)) ∧ Rest C K (Does P) (q + 2) (l ++ [.num m]) w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_prim (h : Rest C K (Does P) q l w) {p : Prim} {n} (a : C q = some 8) (b : C (q + 1) = some p.number) (c : C (q + 2) = some n) :
    ∃ vs v, Opds C K l (q + 3) n vs ∧ p.Gives vs v ∧ Rest C K (Does P) (q + 3 + n) (l ++ [v]) w := by
  cases h <;> only_way a <;> (have := Prim.number_ok p; grind)
theorem Rest.of_join (h : Rest C K (Does P) q l w) {h' x to} (a : C q = some 9) (b : C (q + 1) = some h') (c : C (q + 2) = some x) (d : C (q + 3) = some to) :
    ∃ v, Opd K l x v ∧ Rest C K (Does P) to (l.take h' ++ [v]) w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_same (h : Rest C K (Does P) q l w) {x y to} (a : C q = some 10) (b : C (q + 1) = some x) (c : C (q + 2) = some y) (d : C (q + 3) = some to) :
    ∃ v u t, Opd K l x v ∧ Opd K l y u ∧ Prim.Gives .eq [v, u] (.bool t) ∧ Rest C K (Does P) (if t then q + 4 else to) l w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_less (h : Rest C K (Does P) q l w) {x y to} (a : C q = some 11) (b : C (q + 1) = some x) (c : C (q + 2) = some y) (d : C (q + 3) = some to) :
    ∃ v u t, Opd K l x v ∧ Opd K l y u ∧ Prim.Gives .lt [v, u] (.bool t) ∧ Rest C K (Does P) (if t then q + 4 else to) l w := by
  cases h <;> only_way a <;> grind
theorem Rest.of_never (h : Rest C K (Does P) q l w) (a : C q = some 13) : False := by
  cases h <;> only_way a
end

/-! ### The numbers from a place on -/

def Has (C : Nat → Option Nat) (q : Nat) (ws : List Nat) : Prop := ∀ i x, ws[i]? = some x → C (q + i) = some x
theorem Has.cons {q x ws} (h : Has C q (x :: ws)) : C q = some x ∧ Has C (q + 1) ws :=
  ⟨h 0 x rfl, fun i y e => by have := h (i + 1) y e; rwa [show q + 1 + i = q + (i + 1) by omega]⟩

theorem word_is {a : Nat} {ws r : List Nat} (h : word a ws = some r) : ws = a :: r := by
  cases ws <;> simp_all [word]

/-- The value at a spot. -/
def SpotOk (l : List Val) : Spot → Val → Prop
  | .place x, v => l[x]? = some v
  | .is u, v => v = u
inductive SpotsOk (l : List Val) : List Spot → List Val → Prop
  | nil : SpotsOk l [] []
  | cons {s ss v vs} : SpotOk l s v → SpotsOk l ss vs → SpotsOk l (s :: ss) (v :: vs)

theorem SpotOk.more {l e : List Val} {s : Spot} {v : Val} (h : SpotOk l s v) : SpotOk (l ++ e) s v := by
  cases s with
  | place x => simp only [SpotOk] at *; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  | is u => exact h
theorem SpotsOk.more {l e : List Val} {s : List Spot} {v : List Val} (h : SpotsOk l s v) : SpotsOk (l ++ e) s v := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a.more ih

theorem spot_is {s : Spot} {ws r : List Nat} (h : spot K s ws = some r) : ∃ x, ws = x :: r ∧ ∀ l v, Opd K l x v → SpotOk l s v := by
  cases ws with
  | nil => cases s <;> simp [spot] at h
  | cons x t =>
    cases s with
    | place y => simp [spot] at h; exact ⟨x, by rw [h.2], fun l v o => by simp only [Opd, if_pos h.1.2] at o; rw [← h.1.1]; exact o⟩
    | is u =>
      simp only [spot] at h
      split at h
      · rename_i u' e
        simp at h
        refine ⟨x, by rw [h.2], fun l v o => ?_⟩
        rw [Opd, if_neg (by omega), e] at o
        cases o; exact Val.same_ok h.1.2
      · cases h

theorem spots_is : ∀ {ss : List Spot} {ws r : List Nat} {q : Nat}, spots K ss ws = some r → Has C q ws →
    Has C (q + ss.length) r ∧ ∀ l vs, Opds C K l q ss.length vs → SpotsOk l ss vs
  | [], ws, r, q, h, hq => by simp [spots] at h; subst h; exact ⟨hq, fun l vs o => by cases o; exact .nil⟩
  | s :: ss, ws, r, q, h, hq => by
    simp only [spots, Option.bind_eq_some_iff] at h
    obtain ⟨t, a, b⟩ := h
    obtain ⟨x, rfl, ok⟩ := spot_is a
    obtain ⟨g, ok'⟩ := spots_is b hq.cons.2
    refine ⟨by rwa [show q + (s :: ss).length = q + 1 + ss.length by simp; omega], fun l vs o => ?_⟩
    cases o with
    | cons c d e => rw [hq.cons.1] at c; cases c; exact .cons (ok _ _ d) (ok' _ _ e)
end Machine
