-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Skipped
import Needed

/-! Two calls of a definition whose body reads one of its arguments only, as a projection function
reads nothing but the structure. `unread_sound` says that the other arguments need not be compared,
if both calls have all the arguments that the definition takes to unfold. `needs_enough` is a call
with one argument less where it goes wrong. `unread_then_proofs` adds the arguments after those: what
a field is applied to. A proof among them may be left out as well, but that rests on two facts about
typing which are assumed there and not proved. -/

namespace Reuse

open Term
open Statement (typed equal)

/-- A function of as many arguments as there are domains. -/
def lams : List Term → Term → Term
  | [], b => b
  | A :: As, b => .lam A (lams As b)

/-- Of the variables from `k` on the term reads no other than the one `j` places further. It has no let. -/
def Only (j : Nat) : Nat → Term → Prop
  | k, .bvar i => k ≤ i → i = k + j
  | _, .loc _ _ => True
  | _, .sort _ => True
  | _, .const _ _ => True
  | k, .app f a => Only j k f ∧ Only j k a
  | k, .lam A b => Only j k A ∧ Only j (k + 1) b
  | k, .pi A B => Only j k A ∧ Only j (k + 1) B
  | _, .letE _ _ _ => False

theorem fill_up {vs : List Term} {a : Term} (ha : Below 0 a) (k c : Nat) : fill vs c (up k 0 a) = a := by
  rw [up_below ha (Nat.le_refl 0)]; exact fill_below ha (Nat.zero_le c)

/-- To put a closed value for the outermost variable and then fill the others is to fill them all. -/
theorem fill_put {vs : List Term} {a : Term} (ha : Below 0 a) : ∀ (t : Term) (k : Nat),
    Below (k + vs.length + 1) t → fill vs k (put a (k + vs.length) t) = fill (vs ++ [a]) k t := by
  intro t
  induction t with
  | bvar i =>
    intro k hi
    simp only [Below] at hi
    simp only [put]
    split
    · rename_i h
      simp only [fill]
      split
      · rfl
      · rw [List.getElem?_append_left (by omega)]
    · split
      · rename_i h _
        subst_vars
        rw [fill_up ha]
        simp only [fill]
        rw [ite_eq_right (by omega)]
        simp
      · omega
  | loc => intros; rfl
  | sort => intros; rfl
  | const => intros; rfl
  | app f a hf ha' => intro k h; simp only [put, fill, hf k h.1, ha' k h.2]
  | lam A b hA hb =>
    intro k h
    have := hb (k + 1) (by have := h.2; rwa [show k + 1 + vs.length + 1 = k + vs.length + 1 + 1 by omega])
    rw [show k + 1 + vs.length = k + vs.length + 1 by omega] at this
    simp only [put, fill, hA k h.1, this]
  | pi A b hA hb =>
    intro k h
    have := hb (k + 1) (by have := h.2; rwa [show k + 1 + vs.length + 1 = k + vs.length + 1 + 1 by omega])
    rw [show k + 1 + vs.length = k + vs.length + 1 by omega] at this
    simp only [put, fill, hA k h.1, this]
  | letE A v b hA hv hb =>
    intro k h
    have := hb (k + 1) (by have := h.2.2; rwa [show k + 1 + vs.length + 1 = k + vs.length + 1 + 1 by omega])
    rw [show k + 1 + vs.length = k + vs.length + 1 by omega] at this
    simp only [put, fill, hA k h.1, hv k h.2.1, this]

theorem put_lams (a : Term) : ∀ (As : List Term) (b : Term) (k : Nat),
    ∃ Bs, Bs.length = As.length ∧ put a k (lams As b) = lams Bs (put a (k + As.length) b)
  | [], b, k => ⟨[], rfl, by simp [lams]⟩
  | A :: As, b, k => by
    obtain ⟨Bs, hl, h⟩ := put_lams a As b (k + 1)
    refine ⟨put a k A :: Bs, by simp [hl], ?_⟩
    simp only [lams, put, h, List.length_cons]
    rw [show k + 1 + As.length = k + (As.length + 1) by omega]

variable {W : World} {U : Nat → Prop} {n : Nat} {Γ : List Term}

theorem below_mono : ∀ {t : Term} {k m : Nat}, Below k t → k ≤ m → Below m t := by
  intro t
  induction t <;> intro k m h hm <;> simp_all only [Below]
  case bvar => omega
  case app hf ha => exact ⟨hf h.1 hm, ha h.2 hm⟩
  case lam hA hb => exact ⟨hA h.1 hm, hb h.2 (Nat.succ_le_succ hm)⟩
  case pi hA hb => exact ⟨hA h.1 hm, hb h.2 (Nat.succ_le_succ hm)⟩
  case letE hA hv hb => exact ⟨hA h.1 hm, hv h.2.1 hm, hb h.2.2 (Nat.succ_le_succ hm)⟩

theorem put_closed_below {a : Term} (ha : Below 0 a) : ∀ (t : Term) (k : Nat), Below (k + 1) t → Below k (put a k t) := by
  intro t
  induction t with
  | bvar i =>
    intro k h
    simp only [Below] at h
    simp only [put]
    split
    · simpa [Below]
    · split
      · rw [up_below ha (Nat.le_refl 0)]
        exact below_mono ha (Nat.zero_le _)
      · omega
  | loc => intros; trivial
  | sort => intros; trivial
  | const => intros; trivial
  | app f a hf ha' => intro k h; exact ⟨hf k h.1, ha' k h.2⟩
  | lam A b hA hb => intro k h; exact ⟨hA k h.1, hb (k + 1) h.2⟩
  | pi A b hA hb => intro k h; exact ⟨hA k h.1, hb (k + 1) h.2⟩
  | letE A v b hA hv hb => intro k h; exact ⟨hA k h.1, hv k h.2.1, hb (k + 1) h.2.2⟩

/-- A call with exactly the arguments that the function takes is its body with their values. -/
theorem call_filled (ht : W.trans = true) : ∀ (as As : List Term) (b : Term), as.length = As.length →
    (∀ a ∈ as, Below 0 a) → Below As.length b → Equal W U n Γ (apps (lams As b) as) (fill as.reverse 0 b)
  | [], [], b, _, _, hb => by
    simp only [apps, List.foldl, lams, List.reverse_nil]
    have : fill [] 0 b = b := fill_below hb (Nat.le_refl _)
    rw [this]; exact .refl
  | a :: as, A :: As, b, hl, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hb
    have h0 : Below 0 a := ha a (by simp)
    obtain ⟨Bs, hB, h⟩ := put_lams a As b 0
    rw [Nat.zero_add] at h
    have step : Equal W U n Γ (.app (.lam A (lams As b)) a) (lams Bs (put a As.length b)) := by
      rw [← h]; exact .beta
    have rest := call_filled ht as Bs (put a As.length b) (by omega) (fun x hx => ha x (by simp [hx]))
      (by rw [hB]; exact put_closed_below h0 b _ hb)
    have eq : fill as.reverse 0 (put a As.length b) = fill (a :: as).reverse 0 b := by
      have := fill_put (vs := as.reverse) h0 b 0 (by simpa [hl] using hb)
      simpa [hl] using this
    rw [eq] at rest
    exact .trans ht (apps_equal as step) rest
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h

/-- Equal values for the one variable that is read give equal terms. -/
theorem fill_equal {vs ws : List Term} {j : Nat} {v w : Term} (hv : vs[j]? = some v) (hw : ws[j]? = some w)
    (h : Equal W U n [] v w) : ∀ (b : Term) (k : Nat) (Γ : List Term), Only j k b →
    Equal W U n Γ (fill vs k b) (fill ws k b) := by
  intro b
  induction b with
  | bvar i =>
    intro k Γ hi
    simp only [Only] at hi
    simp only [fill]
    split
    · exact .refl
    · have := hi (by omega)
      subst this
      simp only [Nat.add_sub_cancel_left, hv, hw, Option.getD_some]
      simpa [Statement.inside] using Holds.inside Γ h
  | loc => intros; exact .refl
  | sort => intros; exact .refl
  | const => intros; exact .refl
  | app f a hf ha => intro k Γ h; exact .apps (hf k Γ h.1) (ha k Γ h.2)
  | lam A b hA hb => intro k Γ h; exact .lams (hA k Γ h.1) (hb (k + 1) _ h.2)
  | pi A b hA hb => intro k Γ h; exact .pis (hA k Γ h.1) (hb (k + 1) _ h.2)
  | letE => intro k Γ h; exact h.elim

/-- What the kernel knows of two calls when it leaves out what a projection function does not read.
Both functions unfold to the same body, which reads one argument. The arguments are closed, as
values are. Nothing is asked of the types, nor of the other arguments. -/
structure OneRead (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) (f g : Term) (as bs : List Term) where
  (As Bs : List Term)
  (b x y : Term)
  (j : Nat)
  left : Equal W U n Γ f (lams As b)
  right : Equal W U n Γ g (lams Bs b)
  enough : as.length = As.length
  enough' : bs.length = Bs.length
  body : Below As.length b
  body' : Below Bs.length b
  closed : ∀ a ∈ as, Below 0 a
  closed' : ∀ a ∈ bs, Below 0 a
  only : Only j 0 b
  source : as.reverse[j]? = some x
  source' : bs.reverse[j]? = some y
  found : Equal W U n [] x y

/-- **Leaving out what is not read is right**, if each call has all the arguments it takes to unfold. -/
theorem unread_sound (ht : W.trans = true) {f g : Term} {as bs : List Term} (h : OneRead W U n Γ f g as bs) :
    Equal W U n Γ (apps f as) (apps g bs) :=
  have one := call_filled ht as h.As h.b h.enough h.closed h.body
  have two := call_filled ht bs h.Bs h.b h.enough' h.closed' h.body'
  .trans ht (apps_equal as h.left) (.trans ht one (.trans ht (fill_equal h.source h.source' h.found h.b 0 Γ h.only)
    (.trans ht (.symm two) (.symm (apps_equal bs h.right)))))

/-- The arguments after those. Each pair was found equal, or both are proofs by the types of the two
functions they are given to and nobody looked. -/
inductive Later (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) : Term → Term → List Term → List Term → Prop where
  | nil {f g} : Later W U n Γ f g [] []
  | same {f g a b as bs} : Equal W U n Γ a b → Later W U n Γ (.app f a) (.app g b) as bs →
      Later W U n Γ f g (a :: as) (b :: bs)
  | proof {f g a b as bs P Q B C l} : Typed W U n Γ f (.pi P B) → Typed W U n Γ a P → Typed W U n Γ P (.sort l) →
      l.Same .zero → Typed W U n Γ g (.pi Q C) → Typed W U n Γ b Q → Later W U n Γ (.app f a) (.app g b) as bs →
      Later W U n Γ f g (a :: as) (b :: bs)

/-- Two facts about typing that hold in the theory of Lean and are not proved for this calculus:
equal terms have equal types, and equal function types have equal domains. -/
structure Tame (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) : Prop where
  unique : ∀ {t s A B}, Equal W U n Γ t s → Typed W U n Γ t A → Typed W U n Γ s B → Equal W U n Γ A B
  domains : ∀ {A B A' B'}, Equal W U n Γ (.pi A B) (.pi A' B') → Equal W U n Γ A A'

theorem later_sound (hi : W.irrel = true) (tame : Tame W U n Γ) {f g as bs} (h : Later W U n Γ f g as bs) :
    Equal W U n Γ f g → Equal W U n Γ (apps f as) (apps g bs) := by
  induction h with
  | nil => exact id
  | same hab _ ih => intro hfg; exact ih (.apps hfg hab)
  | proof hf ha hP hl hg hb _ ih =>
    intro hfg
    have hd := tame.domains (tame.unique hfg hf hg)
    exact ih (.apps hfg (.irrel hi hl hP ha (.conv hb hP (.symm hd))))

/-- The rule as the kernel has it: what is not read and what is a proof is left out together. -/
theorem unread_then_proofs (ht : W.trans = true) (hi : W.irrel = true) (tame : Tame W U n Γ) {f g : Term}
    {as bs cs ds : List Term} (h : OneRead W U n Γ f g as bs) (later : Later W U n Γ (apps f as) (apps g bs) cs ds) :
    Equal W U n Γ (apps f (as ++ cs)) (apps g (bs ++ ds)) := by
  have := later_sound hi tame later (unread_sound ht h)
  simpa only [apps, List.foldl_append] using this

/-! ### A missing argument -/

/-- `f x p` is `p`, so `f a` and `f y` are the same as soon as they get their proof. Before that they
are not: one takes a proof of `P a` and the other one of `P y`. Both are well typed. A rule that leaves
out the first argument of a call with one argument would hold them equal. -/
theorem needs_enough : (∀ p, Below 0 p → Equal (world false) (fun _ => True) 9 [] (.app (f a) p) (.app (f y) p)) ∧
    (∃ A, Typed (world false) (fun _ => True) 9 [] (f a) A) ∧ (∃ A, Typed (world false) (fun _ => True) 9 [] (f y) A) ∧
    ¬ Equal (world false) (fun _ => True) 9 [] (f a) (f y) := by
  have unfolds : Equal (world false) (fun _ => True) 9 [] (.const 8 []) (lams [T, P (.bvar 0)] (.bvar 0)) :=
    .delta (d := ⟨[], .pi T (.pi (P (.bvar 0)) (P (.bvar 1))), some (.lam T (.lam (P (.bvar 0)) (.bvar 0)))⟩)
      (by omega) rfl rfl rfl
  have typed : Typed (world false) (fun _ => True) 9 [] (.const 8 []) (.pi T (.pi (P (.bvar 0)) (P (.bvar 1)))) :=
    .const (d := ⟨[], .pi T (.pi (P (.bvar 0)) (P (.bvar 1))), some (.lam T (.lam (P (.bvar 0)) (.bvar 0)))⟩)
      (by omega) rfl rfl (by simp)
  refine ⟨fun p hp => ?_, ⟨_, .app typed (has_a (by omega))⟩, ⟨_, .app typed (has_loc (by omega) 0)⟩, fun h => ?_⟩
  · exact unread_sound rfl (f := .const 8 []) (g := .const 8 []) (as := [a, p]) (bs := [y, p])
      { As := [T, P (.bvar 0)], Bs := [T, P (.bvar 0)], b := .bvar 0, x := p, y := p, j := 0
        left := unfolds, right := unfolds, enough := rfl, enough' := rfl
        body := by simp [Below], body' := by simp [Below]
        closed := by simp [Below, a, hp], closed' := by simp [Below, y, hp]
        only := by simp [Only], source := rfl, source' := rfl, found := .refl }
  · -- The domain of the one function has the token of `a`, that of the other one has not.
    have h := congrFun (equal_den h none_) (.dom (.const 5))
    have beta : ∀ X : Den, (constant 8).app X = Den.lam X id := fun X =>
      Continuous.beta (f := fun X => Den.lam X id) ⟨fun X Y h t ht => by
        cases t <;> try exact ht.elim
        · exact h _ ht
        · exact ht, fun X t ht => by
        cases t <;> try exact ht.elim
        · exact ⟨[_], fun s hs => by rw [List.mem_singleton.mp hs]; exact ht, by simp [listed, Den.lam]⟩
        · exact ⟨[], by simp, ht⟩⟩ X
    simp only [f, den, beta] at h
    simp [Den.lam, a, y, den, constant] at h

end Reuse
