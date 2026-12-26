-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calculus

/-! Two calls of one function are compared, and the arguments that are proofs are left out.
The mark of a place is read off the written type of the function: it has a binder there, and the
type of that binder is a proposition. `skipped_sound` says that the two calls are equal by the
rules of the calculus, which chain equalities. Lean's own comparison does not chain them, so it may
refuse such a pair. That is a difference in what is found, not in what is true. -/

namespace Reuse

open Term
open Statement (typed equal)

def apps (f : Term) (as : List Term) : Term := as.foldl .app f

/-- The type written at the binder that the next argument meets, after the arguments `as`. -/
def dom : Term → List Term → Term
  | .pi A _, [] => A
  | .pi _ B, a :: as => dom (put a 0 B) as
  | t, _ => t
termination_by _ as => as.length

/-- The type has at least `k` binders as it is written. -/
def Written : Nat → Term → Prop
  | 0, _ => True
  | k + 1, .pi _ B => Written k B
  | _ + 1, _ => False

/-- The type at binder `k` as a function of the arguments before it. -/
def domFun : Nat → Term → Term
  | 0, .pi A _ => A
  | k + 1, .pi A B => .lam A (domFun k B)
  | _, t => t

theorem Written.put {a : Term} : ∀ {k : Nat} {t : Term} (i : Nat), Written k t → Written k (put a i t)
  | 0, _, _, _ => by simp [Written]
  | k + 1, .pi A B, i, h => by
    simp only [Term.put, Written] at h ⊢
    exact Written.put (i + 1) h

theorem put_domFun {a : Term} : ∀ {k : Nat} {t : Term} (i : Nat), Written (k + 1) t →
    put a i (domFun k t) = domFun k (put a i t)
  | 0, .pi A B, i, _ => by simp [domFun, Term.put]
  | k + 1, .pi A B, i, h => by
    simp only [Written] at h
    simp only [domFun, Term.put, put_domFun (i + 1) (by exact h)]

variable {W : World} {U : Nat → Prop} {n : Nat} {Γ : List Term}

theorem apps_equal (as : List Term) : ∀ {f g : Term}, Equal W U n Γ f g →
    Equal W U n Γ (apps f as) (apps g as) := by
  induction as with
  | nil => intro f g h; exact h
  | cons a as ih => intro f g h; exact ih (.apps h .refl)

/-- The type at a binder is its function applied to the arguments before it. -/
theorem dom_equal (ht : W.trans = true) : ∀ (as : List Term) {T : Term}, Written (as.length + 1) T →
    Equal W U n Γ (apps (domFun as.length T) as) (dom T as)
  | [], .pi A B, _ => by simp only [apps, List.foldl, List.length, domFun, dom]; exact .refl
  | a :: as, .pi A B, h => by
    have hB : Written (as.length + 1) B := h
    have step : Equal W U n Γ (.app (.lam A (domFun as.length B)) a) (domFun as.length (put a 0 B)) := by
      rw [← put_domFun 0 hB]; exact .beta
    simp only [dom, List.length, domFun]
    exact .trans ht (apps_equal as step) (dom_equal ht as (hB.put 0))

/-- What is known of the two lists of arguments. Each side is typed on its own. At each place the
two arguments were found equal, or the type at the binder is a proposition and nobody looked. -/
inductive Compared (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) (T : Term) :
    List Term → List Term → Prop where
  | nil : Compared W U n Γ T [] []
  | next {as bs a b l} : Compared W U n Γ T as bs → Written (as.length + 1) T →
      Typed W U n Γ (dom T as) (.sort l) →
      Typed W U n Γ a (dom T as) → Typed W U n Γ b (dom T bs) →
      (Equal W U n Γ a b ∨ l.Same .zero) →
      Compared W U n Γ T (as ++ [a]) (bs ++ [b])

theorem Compared.length {T as bs} (h : Compared W U n Γ T as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | next _ _ _ _ _ _ ih => simp [ih]

/-- **Leaving out the proofs is right.** Neither the arguments that were skipped nor their types
were compared, and still the two calls are equal by the rules. -/
theorem skipped_sound (ht : W.trans = true) (hi : W.irrel = true) {T as bs}
    (h : Compared W U n Γ T as bs) : ∀ {f g : Term}, Equal W U n Γ f g →
    Equal W U n Γ (apps f as) (apps g bs) := by
  induction h with
  | nil => intro f g h; exact h
  | @next as bs a b l hc hw hs ha hb hab ih =>
    intro f g hfg
    have hlen := hc.length
    have types : Equal W U n Γ (dom T bs) (dom T as) := by
      have h1 := dom_equal (W := W) (U := U) (n := n) (Γ := Γ) ht as hw
      have h2 := dom_equal (W := W) (U := U) (n := n) (Γ := Γ) ht bs (hlen ▸ hw)
      rw [← hlen] at h2
      exact .trans ht (.symm h2) (.trans ht (.symm (ih .refl)) h1)
    have hab' : Equal W U n Γ a b := by
      rcases hab with h | h
      · exact h
      · exact .irrel hi h hs ha (.conv hb hs types)
    simp only [apps, List.foldl_append, List.foldl]
    exact .apps (ih hfg) hab'

/-- So a verdict that follows from the comparison holds as well: a value of the one type is a value
of the other. -/
theorem skipped_conv (ht : W.trans = true) (hi : W.irrel = true) {T as bs t f l}
    (h : Compared W U n Γ T as bs) (known : Typed W U n Γ t (apps f as))
    (ok : Typed W U n Γ (apps f bs) (.sort l)) : Typed W U n Γ t (apps f bs) :=
  .conv known ok (skipped_sound ht hi h .refl)

end Reuse
