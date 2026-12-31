-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Answers
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! A substitution, one line after the other. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### With values -/

/-- What the lines of this substitution are about. -/
structure Values (nm : W → Name) (m : M) (vs : List Expr) : Prop where
  few : m._valueCount.toNat ≤ 2 ^ 24
  last : Last (table m) nm m._valueCount.toNat m._subject vs
  closed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true
  value : ∀ i (h : i < vs.length), Ex (table m) nm (m._values.getD i 0#32) vs[i]
  rows : ∀ r : W, r.toNat < m._rowCount.toNat → r = 0#32 ∨ ∃ e, Ex (table m) nm (row m r).Term e ∧ Ex (table m) nm (row m r).Result (e.instantiateList vs (row m r).Offset.toNat)

theorem Good.values (g : Good nm D env m) (s : m._session = 1#32) : ∃ vs, Values nm m vs := by
  cases g.rows with
  | none a _ => exact absurd s a
  | values _ few size b c d e => exact ⟨_, few, b, c, d, e⟩
  | levels a => rw [s] at a; exact absurd a (by decide)

theorem row_there (r : W) (h : r.toNat < m._rows.size) : m._rows.getInternal r.toNat h = row m r := by simp only [row, Array.getD, dite_eq_left h]

theorem value_is {vs : List Expr} (v : Values nm m vs) (i : W) : (m.Value i).ifReturns fun r => r = 0#32 ∨ ∃ h : i.toNat < vs.length, Ex (table m) nm r vs[i.toNat] := by
  unfold Compiled.Diesis.Rules.Rules.Value
  split
  · rename_i lt
    split
    · have : i.toNat < vs.length := by rw [v.last.length]; simpa [BitVec.ult] using lt
      refine .inr ⟨this, ?_⟩
      have := v.value _ this
      simpa only [Array.getD, dite_eq_left (by assumption : i.toNat < m._values.size)] using this
    · trivial
  · exact .inl rfl

/-- A variable becomes its value, behind the binders that stand around it. -/
theorem variable_becomes {vs : List Expr} (closed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) (j o : Nat) (h : o ≤ j) (lt : j - o < vs.length) : (Expr.bvar j).instantiateList vs o = vs[j - o] := by
  rw [instantiateList, ite_eq_right (by omega), dite_eq_left lt]
  exact instantiateList_eq_self (looseBVarsBounded_mono (Nat.zero_le _) (closed _ (List.getElem_mem lt)))

theorem part_is (g : Good nm D env m) {vs : List Expr} (v : Values nm m vs) (t o r : W) (small : o.toNat < 2 ^ 31) : (m.Part_int_int_int t o r).ifReturns fun p => ∀ x, Ex (table m) nm p x → ∀ e, Ex (table m) nm t e → x = e.instantiateList vs o.toNat := by
  unfold Compiled.Diesis.Rules.Rules.Part_int_int_int
  run g
  split
  · rename_i lt
    split
    · rename_i one
      refine Outcome.ifReturns_mono (value_is v _) fun p h x hx e he => ?_
      cases he with
      | bvar k =>
        have ok := g.ok (.bvar k)
        have b := ok.few
        have lo := ok.loose (loose (node m t)).toNat (Nat.le_refl _)
        simp only [looseBVarsBounded, decide_eq_true_eq] at lo
        simp only [table_node] at *
        have n1 := v.few; have n2 := v.last.length
        rcases h with rfl | ⟨h, y⟩
        · exact absurd rfl (g.notZero hx)
        · have low : o.toNat ≤ (node m t).First.toNat ∧ ((node m t).First - o).toNat = (node m t).First.toNat - o.toNat := by
            rw [BitVec.toNat_sub] at h ⊢; omega
          rw [hx.one y, variable_becomes v.closed _ _ low.1 (by omega)]
          congr 1; exact low.2
      | _ => simp_all
    split
    · split
      · simp only [Outcome.value_ifReturns]
        split
        · rename_i lt' _ h
          intro x hx e he
          simp only [row_there, Bool.and_eq_true, decide_eq_true_eq] at h hx
          simp only [BitVec.ult, decide_eq_true_eq] at lt'
          rcases v.rows r lt' with z | ⟨e', y, z⟩
          · subst z; exact absurd (h.1 ▸ g.firstRow) (g.notZero he)
          · obtain ⟨rfl, rfl⟩ := h
            rw [he.one y]; exact hx.one z
        · exact fun x hx => absurd rfl (g.notZero hx)
      · trivial
    · exact fun x hx => absurd rfl (g.notZero hx)
  · rename_i le
    intro x hx e he
    rw [hx.one he, instantiateList_eq_self]
    have ok := g.ok he
    have b := ok.few
    have := range32 o; have := range32 (loose (node m t))
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at le
    exact ok.loose _ (by omega)
/-! The term of each kind with values, if its parts are the parts with values. -/
section
variable {t r : W} {vs : List Expr} {o : Nat}
/-- This part becomes that one. -/
def Part (T : Table) (nm : W → Name) (vs : List Expr) (o : Nat) (p q : W) : Prop := ∀ x, Ex T nm q x → ∀ e, Ex T nm p e → x = e.instantiateList vs o

theorem line_app {e x : Expr} (he : Ex T nm t e) (hx : Ex T nm r x) (k : kind (T.node t) = 5#32) (k' : kind (T.node r) = 5#32)
    (h1 : Part T nm vs o (T.node t).First (T.node r).First) (h2 : Part T nm vs o (T.node t).Second (T.node r).Second) : ∃ e, Ex T nm t e ∧ Ex T nm r (e.instantiateList vs o) := by
  refine ⟨e, he, ?_⟩
  cases he with
  | app _ f a => cases hx with
    | app _ f' a' => rw [instantiateList, ← h1 _ f' _ f, ← h2 _ a' _ a]; exact .app k' f' a'
    | _ => simp_all
  | _ => simp_all

theorem line_binder {e x : Expr} (he : Ex T nm t e) (hx : Ex T nm r x) (k : kind (T.node t) = 6#32 ∨ kind (T.node t) = 7#32) (same : kind (T.node t) = kind (T.node r))
    (h1 : Part T nm vs o (T.node t).First (T.node r).First) (h2 : Part T nm vs (o + 1) (T.node t).Second (T.node r).Second) : ∃ e, Ex T nm t e ∧ Ex T nm r (e.instantiateList vs o) := by
  refine ⟨e, he, ?_⟩
  rcases k with k | k <;> have k' := same ▸ k
  · cases he with
    | lam _ f a => cases hx with
      | lam _ f' a' => rw [instantiateList, ← h1 _ f' _ f, ← h2 _ a' _ a]; exact .lam k' f' a'
      | _ => simp_all
    | _ => simp_all
  · cases he with
    | pi _ f a => cases hx with
      | pi _ f' a' => rw [instantiateList, ← h1 _ f' _ f, ← h2 _ a' _ a]; exact .pi k' f' a'
      | _ => simp_all
    | _ => simp_all

theorem line_let {e x : Expr} (he : Ex T nm t e) (hx : Ex T nm r x) (k : kind (T.node t) = 8#32) (k' : kind (T.node r) = 8#32)
    (h1 : Part T nm vs o (T.node t).First (T.node r).First) (h2 : Part T nm vs o (T.node t).Second (T.node r).Second) (h3 : Part T nm vs (o + 1) (T.node t).Third (T.node r).Third) :
    ∃ e, Ex T nm t e ∧ Ex T nm r (e.instantiateList vs o) := by
  refine ⟨e, he, ?_⟩
  cases he with
  | letE _ f a b => cases hx with
    | letE _ f' a' b' => rw [instantiateList, ← h1 _ f' _ f, ← h2 _ a' _ a, ← h3 _ b' _ b]; exact .letE k' f' a' b'
    | _ => simp_all
  | _ => simp_all

theorem line_proj {e x : Expr} (he : Ex T nm t e) (hx : Ex T nm r x) (k : kind (T.node t) = 11#32) (k' : kind (T.node r) = 11#32) (h1 : (T.node r).First = (T.node t).First) (h2 : (T.node r).Second = (T.node t).Second)
    (h3 : Part T nm vs o (T.node t).Third (T.node r).Third) : ∃ e, Ex T nm t e ∧ Ex T nm r (e.instantiateList vs o) := by
  refine ⟨e, he, ?_⟩
  cases he with
  | proj _ a => cases hx with
    | proj _ a' => rw [instantiateList, ← h3 _ a' _ a, ← h1, ← h2]; exact .proj k' a'
    | _ => simp_all
  | _ => simp_all
end

/-- The line is written if it was found right. -/
theorem line (g : Good nm D env m) {vs : List Expr} (s : m._session = 1#32) (v : Values nm m vs) (t o r : W) (b : Bool)
    (ok : b = true → ∃ e, Ex (table m) nm t e ∧ Ex (table m) nm r (e.instantiateList vs o.toNat)) :
    Keeps nm D env m (if b then m.AddRow t o r else .value (0#32, m)) := by
  split
  · rename_i h
    refine addRow g t o r ⟨fun _ vs' l _ => ?_, fun s' => by rw [s] at s'; exact absurd s' (by decide)⟩
    rw [l.one v.last]; exact ok h
  · exact Kept.refl g

end Allegro
