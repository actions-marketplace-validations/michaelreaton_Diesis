-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calculations
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! Looking at the parts of a tree. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {r : Runner}

theorem isNumber_ok {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) : (t.IsNumber i).ifReturns fun x => (x = true ∧ ∃ n, v = .num n) ∨ (x = false ∧ ∃ tag vs, v = .con tag vs) := by
  simp only [TreeTable.IsNumber]
  cases kind h with
  | small n few is => subst is; rw [not_slt (by omega), ite_eq_left rfl]; exact .inl ⟨rfl, n, rfl⟩
  | large n k x many place few head => rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, not_slt few]; exact .inl ⟨rfl, n, rfl⟩
  | tree tag vs place ht hn head => rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, head_slt ht hn]; exact .inr ⟨rfl, tag, vs, rfl⟩

theorem branches_ok {t : TreeTable} {tag : Nat} {vs : List Val} {i : BitVec 32} (h : Is t (.con tag vs) i) : (t.Branches i).ifReturns fun x => x = BitVec.ofNat 32 vs.length ∧ vs.length < 256 := by
  simp only [TreeTable.Branches]
  cases kind h with
  | tree tag vs place ht hn head => rw [ite_eq_left (lt_of_some head), getD_of head, head_count ht hn]; exact ⟨rfl, hn⟩

theorem branch_ok {t : TreeTable} (good : Good t) {tag : Nat} {vs : List Val} {i j : BitVec 32} (h : Is t (.con tag vs) i) (l : j.toNat < vs.length) : (t.Branch i j).ifReturns fun x => Is t vs[j.toNat] x := by
  simp only [TreeTable.Branch]
  have := good.size
  cases kind h with
  | tree tag vs place ht hn head parts =>
    have p : (i + 2#32 + j).toNat = i.toNat + 2 + j.toNat := by rw [BitVec.toNat_add, add_small i 2 place (by decide)]; omega
    obtain ⟨c, c1, c2⟩ := parts _ l
    rw [p, getD_of c1, ite_eq_left (lt_of_some c1)]; exact c2

/-- The tag says that this is a tree. -/
theorem tag_ok {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) : (t.Tag i).ifReturns fun x => ∀ n, n < 2 ^ 22 → x = BitVec.ofNat 32 n → ∃ vs, v = .con n vs := by
  simp only [TreeTable.Tag]
  have size := good.size
  split
  case isFalse => trivial
  rename_i inside
  intro n hn e
  cases kind h with
  | small m few is => rw [is, not_toNat (by omega)] at inside; omega
  | large m k x many place few head =>
    rw [getD_of head] at e
    have := large_tag few
    rw [e, place_slt (by rw [toNat_ofNat (by omega)]; omega)] at this; cases this
  | tree tag vs place ht hv head =>
    rw [getD_of head, head_tag ht hv] at e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat (by omega), toNat_ofNat (by omega)] at this
    exact ⟨vs, by rw [this]⟩

theorem head_ok (good : Good r._trees) {v : Val} {i : BitVec 32} (h : Is r._trees v i) : (r.Head i).ifReturns fun x => Is r._trees (v.part 0) x := by
  simp only [Runner.Head, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (isNumber_ok h) ?_
  rintro x (⟨rfl, _⟩ | ⟨rfl, tag, vs, rfl⟩)
  · rw [ite_eq_left rfl]; trivial
  rw [ite_eq_right (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok h) ?_
  rintro _ ⟨rfl, hn⟩
  split; · trivial
  rename_i ne
  have : 0 < vs.length := Nat.pos_of_ne_zero fun e => ne (by rw [e])
  refine Outcome.ifReturns_mono (branch_ok good h (j := 0#32) this) fun x is => ?_
  simp only [Val.part, Val.args, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem this]; exact is

end Loop
