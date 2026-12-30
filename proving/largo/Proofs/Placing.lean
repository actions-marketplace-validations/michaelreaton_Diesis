-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Matching

/-!
# From the functions, one by one, to the program

`Placed`: the functions stand one after the other, and the numbers of each run like the function.
-/
open Dotnet
namespace Machine

/-- From the place `q` on stand these functions: their numbers, what they are, how many values they take, and where they begin. -/
inductive Placed (K : List Val) : Nat → List (List Nat) → List Code → List Nat → List Nat → Prop
  | nil {q} : Placed K q [] [] [] []
  | cons {q n next k : Nat} {w hints : List Nat} {c : Code} {ws : List (List Nat)} {cs : List Code} {ks ss : List Nat} :
      function K k q c w hints = true → w.length = n → q + n = next → Placed K next ws cs ks ss → Placed K q (w :: ws) (c :: cs) (k :: ks) (q :: ss)

theorem Placed.at {K : List Val} {C : Nat → Option Nat} {q : Nat} {ws : List (List Nat)} {cs : List Code} {ks ss : List Nat} (h : Placed K q ws cs ks ss) (numbers : Has C q ws.flatten) :
    ∀ (f s n : Nat), ss[f]? = some s → ks[f]? = some n → ∃ c w hints, cs[f]? = some c ∧ function K n s c w hints = true ∧ Has C s w := by
  induction h with
  | nil => intro f s n h; simp at h
  | @cons q n next k w hints c ws cs ks ss checked len sum _ ih =>
    subst len sum
    rw [List.flatten_cons] at numbers
    have here : Has C q w := fun i x e => numbers i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e)
    have rest : Has C (q + w.length) ws.flatten := fun i x e => by
      rw [Nat.add_assoc]; exact numbers (w.length + i) x (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact e)
    intro f s n e1 e2
    cases f with
    | zero => simp at e1 e2; subst e1 e2; exact ⟨c, w, hints, rfl, checked, here⟩
    | succ f => exact ih rest f s n e1 e2

/-- Running the numbers gives what the program gives. -/
theorem Placed.program {K : List Val} {ws : List (List Nat)} {cs : List Code} {ks ss before words : List Nat} (h : Placed K 1 ws cs ks ss) (first : before = [13]) (all : words = (before :: ws).flatten) :
    ∀ (f s n : Nat), ss[f]? = some s → ks[f]? = some n → ∀ vs w, vs.length = n → Rest (fun q => words[q]?) K (Does cs) s vs w → Does cs f vs w := by
  subst first all
  intro f s n e1 e2 vs w len rest
  have numbers : Has (fun q => (([13] : List Nat) :: ws).flatten[q]?) 1 ws.flatten := fun i x e => by
    show (13 :: ws.flatten)[1 + i]? = _; rw [Nat.add_comm]; exact e
  obtain ⟨c, u, hints, fc, checked, there⟩ := h.at numbers f s n e1 e2
  exact ⟨c, fc, function_ok rfl checked there vs len w rest⟩
end Machine
