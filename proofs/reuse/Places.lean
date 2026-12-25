-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Renaming
import Skipped

/-! `Skipped.lean` proves that two calls are equal if they agree at all places but those of proofs.
Lean compares the places of proofs too: it infers both types and its answer is whether these are
found equal. Does it find them equal? Its search does not chain equalities, so this does not
follow from `skipped_sound`. Here it is proved for one fragment.

The fragment: every written type is made of constants applied to arguments, sorts, bound variables
and binders (`Plain`), and the type inferred for a proof that was left out is the written one, with
the arguments before it put in. Outside of it are types that apply a variable, types with a
redex or `let`, constants that compute (a recursor, a projection), and a proof whose inferred type
is only convertible to the written one. For those the question stays open. -/

namespace Reuse

open Term

/-- The arguments at the same places are related, and there are as many on both sides. -/
inductive Each (R : Term → Term → Prop) : List Term → List Term → Prop where
  | nil : Each R [] []
  | cons {a b as bs} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

/-- What is asked of a search. It may find more, and need not chain what it finds. `free c` says
that the constant `c` does not compute, or is compared by its arguments first. -/
structure Search where
  found : Term → Term → Prop
  /-- The type inferred for a proof. -/
  infer : Term → Term → Prop
  free : Nat → Prop
  same : ∀ t, found t t
  spine : ∀ {c ls as bs}, free c → Each found as bs → found (apps (.const c ls) as) (apps (.const c ls) bs)
  pis : ∀ {A A' B B'}, found A A' → found B B' → found (.pi A B) (.pi A' B')
  lams : ∀ {A A' b b'}, found A A' → found b b' → found (.lam A b) (.lam A' b')
  proofs : ∀ {p q P Q}, infer p P → infer q Q → found P Q → found p q

/-- The fragment: how a type may be written. -/
inductive Plain (free : Nat → Prop) : Term → Prop where
  | bvar (i) : Plain free (.bvar i)
  | sort (l) : Plain free (.sort l)
  | spine {c ls as} : free c → (∀ a ∈ as, Plain free a) → Plain free (apps (.const c ls) as)
  | pi {A B} : Plain free A → Plain free B → Plain free (.pi A B)
  | lam {A b} : Plain free A → Plain free b → Plain free (.lam A b)

/-- One text with closed terms put in that were found equal in pairs: two terms, or two lists of
arguments. -/
inductive Alike (S : Search) : Term ⊕ List Term → Term ⊕ List Term → Prop where
  | found {t s} : S.found t s → Below 0 t → Below 0 s → Alike S (.inl t) (.inl s)
  | bvar (i) : Alike S (.inl (.bvar i)) (.inl (.bvar i))
  | sort (l) : Alike S (.inl (.sort l)) (.inl (.sort l))
  | spine {c ls as bs} : S.free c → Alike S (.inr as) (.inr bs) →
      Alike S (.inl (apps (.const c ls) as)) (.inl (apps (.const c ls) bs))
  | nil : Alike S (.inr []) (.inr [])
  | cons {a b as bs} : Alike S (.inl a) (.inl b) → Alike S (.inr as) (.inr bs) →
      Alike S (.inr (a :: as)) (.inr (b :: bs))
  | pi {A A' B B'} : Alike S (.inl A) (.inl A') → Alike S (.inl B) (.inl B') →
      Alike S (.inl (.pi A B)) (.inl (.pi A' B'))
  | lam {A A' b b'} : Alike S (.inl A) (.inl A') → Alike S (.inl b) (.inl b') →
      Alike S (.inl (.lam A b)) (.inl (.lam A' b'))

variable {S : Search}

theorem Plain.alike {t : Term} (h : Plain S.free t) : Alike S (.inl t) (.inl t) := by
  induction h with
  | bvar i => exact .bvar i
  | sort l => exact .sort l
  | @spine c ls as hc _ ih =>
    refine .spine hc ?_
    clear hc
    induction as with
    | nil => exact .nil
    | cons a as iha =>
      exact .cons (ih a (by simp)) (iha (fun a h => by simp_all) fun a h => ih a (by simp [h]))
  | pi _ _ h1 h2 => exact .pi h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2

/-- The search finds two such terms equal. -/
theorem Alike.finds {x y} (h : Alike S x y) : match x, y with
    | .inl t, .inl s => S.found t s
    | .inr as, .inr bs => Each S.found as bs
    | _, _ => False := by
  induction h with
  | found h _ _ => exact h
  | bvar i => exact S.same _
  | sort l => exact S.same _
  | spine hc _ ih => exact S.spine hc ih
  | nil => exact .nil
  | cons _ _ h1 h2 => exact .cons h1 h2
  | pi _ _ h1 h2 => exact S.pis h1 h2
  | lam _ _ h1 h2 => exact S.lams h1 h2

theorem put_apps (a : Term) (k : Nat) : ∀ (as : List Term) (f : Term), put a k (apps f as) = apps (put a k f) (as.map (put a k))
  | [], _ => rfl
  | b :: as, f => put_apps a k as (.app f b)

/-- One argument more on both sides. -/
theorem Alike.put {a b : Term} (hab : S.found a b) (ha : Below 0 a) (hb : Below 0 b) {x y} (h : Alike S x y) :
    ∀ k, Alike S (x.map (put a k) (List.map (put a k))) (y.map (put b k) (List.map (put b k))) := by
  induction h with
  | found h ht hs =>
    intro k
    simpa only [Sum.map_inl, put_below ht (Nat.zero_le k), put_below hs (Nat.zero_le k)] using .found h ht hs
  | bvar i =>
    intro k
    simp only [Sum.map_inl, Term.put]
    split
    · exact .bvar i
    · split
      · rw [up_below ha (Nat.le_refl 0), up_below hb (Nat.le_refl 0)]; exact .found hab ha hb
      · exact .bvar _
  | sort l => intro k; exact .sort l
  | spine hc _ ih => intro k; simp only [Sum.map_inl, put_apps]; exact .spine hc (ih k)
  | nil => intro k; exact .nil
  | cons _ _ h1 h2 => intro k; exact .cons (h1 k) (h2 k)
  | pi _ _ h1 h2 => intro k; exact .pi (h1 k) (h2 (k + 1))
  | lam _ _ h1 h2 => intro k; exact .lam (h1 k) (h2 (k + 1))

/-- Two types that go back to one text with at least `k` binders. -/
inductive Binders (S : Search) : Nat → Term → Term → Prop where
  | zero {T T'} : Binders S 0 T T'
  | succ {k A A' B B'} : Alike S (.inl A) (.inl A') → Binders S k B B' → Binders S (k + 1) (.pi A B) (.pi A' B')

theorem Binders.put {a b : Term} (hab : S.found a b) (ha : Below 0 a) (hb : Below 0 b) {k T T'} (h : Binders S k T T') :
    ∀ i, Binders S k (put a i T) (put b i T') := by
  induction h with
  | zero => intro i; exact .zero
  | succ hA _ ih => intro i; exact .succ (hA.put hab ha hb i) (ih (i + 1))

/-- The written type of a constant whose first `k` domains are in the fragment. -/
def PlainTo (free : Nat → Prop) : Nat → Term → Prop
  | 0, _ => True
  | k + 1, .pi A B => Plain free A ∧ PlainTo free k B
  | _ + 1, _ => False

theorem PlainTo.binders : ∀ {k T}, PlainTo S.free k T → Binders S k T T
  | 0, _, _ => .zero
  | _ + 1, .pi _ _, h => .succ h.1.alike (PlainTo.binders h.2)

/-- What a comparison that leaves out proofs has seen of two calls whose functions have the types
`T` and `T'`. At each place the arguments were found equal, or nobody looked. A place may be left
out if the type inferred for either argument is the written one. -/
inductive Left (S : Search) : Term → Term → List Term → List Term → Prop where
  | nil {T T'} : Left S T T' [] []
  | found {A A' B B' a b as bs} : S.found a b → Below 0 a → Below 0 b →
      Left S (put a 0 B) (put b 0 B') as bs → Left S (.pi A B) (.pi A' B') (a :: as) (b :: bs)
  | proof {A A' B B' a b as bs} : S.infer a A → S.infer b A' → Below 0 a → Below 0 b →
      Left S (put a 0 B) (put b 0 B') as bs → Left S (.pi A B) (.pi A' B') (a :: as) (b :: bs)

theorem Left.finds {T T' as bs} (h : Left S T T' as bs) :
    ∀ {k}, Binders S k T T' → as.length ≤ k → Each S.found as bs := by
  induction h with
  | nil => intro _ _ _; exact .nil
  | found hab ha hb _ ih =>
    intro k like hk
    cases like with
    | zero => simp at hk
    | succ _ hB => exact .cons hab (ih (hB.put hab ha hb 0) (by simpa using hk))
  | proof ia ib ha hb _ ih =>
    intro k like hk
    cases like with
    | zero => simp at hk
    | succ hA hB =>
      have hab := S.proofs ia ib hA.finds
      exact .cons hab (ih (hB.put hab ha hb 0) (by simpa using hk))

/-- **In the fragment nothing is lost.** If a comparison that leaves out proofs says yes, a search
that looks at every place says yes too, though it chains nothing. -/
theorem places_found {T as bs} (written : PlainTo S.free as.length T) (h : Left S T T as bs) :
    Each S.found as bs := h.finds written.binders (Nat.le_refl _)

/-- And so it finds the two calls equal. -/
theorem calls_found {T c ls as bs} (hc : S.free c) (written : PlainTo S.free as.length T)
    (h : Left S T T as bs) : S.found (apps (.const c ls) as) (apps (.const c ls) bs) :=
  S.spine hc (places_found written h)

theorem Each.eq : ∀ {as bs : List Term}, Each (· = ·) as bs → as = bs
  | _, _, .nil => rfl
  | _, _, .cons rfl h => by rw [h.eq]

/-- What is asked of a search can be met: this one finds nothing but the same term. -/
def Search.plain : Search where
  found := (· = ·)
  infer _ _ := False
  free _ := True
  same _ := rfl
  spine _ h := by rw [h.eq]
  pis h h' := by rw [h, h']
  lams h h' := by rw [h, h']
  proofs h := h.elim

/-! The condition that the inferred type is the written one is needed. Below a search meets all
that is asked, two proofs are inferred at types that it finds equal to the written ones, and it
does not find the proofs equal, because it chains nothing. -/

/-- Constant 0 is the written type, 1 and 2 are the inferred ones, 3 and 4 the proofs. -/
def gap (t s : Term) : Prop := t = s ∨ (t = .const 1 [] ∧ s = .const 0 []) ∨ (t = .const 0 [] ∧ s = .const 2 [])

/-- The least relation that does what a search has to do, with these inferred types. -/
inductive Gap : Term → Term → Prop where
  | gap {t s} : gap t s → Gap t s
  | app {f g a b} : Gap f g → Gap a b → Gap (.app f a) (.app g b)
  | pi {A A' B B'} : Gap A A' → Gap B B' → Gap (.pi A B) (.pi A' B')
  | lam {A A' B B'} : Gap A A' → Gap B B' → Gap (.lam A B) (.lam A' B')
  | proofs {p q P Q} : (p = .const 3 [] ∧ P = .const 1 [] ∨ p = .const 4 [] ∧ P = .const 2 []) →
      (q = .const 3 [] ∧ Q = .const 1 [] ∨ q = .const 4 [] ∧ Q = .const 2 []) → Gap P Q → Gap p q

theorem Gap.each {as bs : List Term} (h : Each Gap as bs) : ∀ {f g}, Gap f g → Gap (apps f as) (apps g bs) := by
  induction h with
  | nil => intro f g h; exact h
  | cons h _ ih => intro f g hf; exact ih (.app hf h)

def Search.gap : Search where
  found := Gap
  infer p P := p = .const 3 [] ∧ P = .const 1 [] ∨ p = .const 4 [] ∧ P = .const 2 []
  free _ := True
  same _ := .gap (.inl rfl)
  spine _ h := Gap.each h (.gap (.inl rfl))
  pis := .pi
  lams := .lam
  proofs := .proofs

/-- No `1 = 2`, although `1 = 0` and `0 = 2` are found. -/
theorem not_chained {t s} (h : Gap t s) : ¬ (t = .const 1 [] ∧ s = .const 2 []) := by
  induction h with
  | gap h => rintro ⟨rfl, rfl⟩; simp [Reuse.gap] at h
  | proofs h _ _ _ => rintro ⟨rfl, rfl⟩; simp at h
  | _ => simp

theorem needs_written : Search.gap.found (.const 1 []) (.const 0 []) ∧ Search.gap.found (.const 0 []) (.const 2 []) ∧
    Search.gap.infer (.const 3 []) (.const 1 []) ∧ Search.gap.infer (.const 4 []) (.const 2 []) ∧
    ¬ Search.gap.found (.const 3 []) (.const 4 []) := by
  refine ⟨.gap (.inr (.inl ⟨rfl, rfl⟩)), .gap (.inr (.inr ⟨rfl, rfl⟩)), .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, fun h => ?_⟩
  change Gap _ _ at h
  cases h with
  | gap h => simp [Reuse.gap] at h
  | proofs hp hq h =>
    simp at hp hq; subst hp hq
    exact not_chained h ⟨rfl, rfl⟩

end Reuse
