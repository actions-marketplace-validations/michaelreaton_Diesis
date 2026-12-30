-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import LargeNumbers
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! Whether two numbers stand for the same value. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem same_step {t : TreeTable} (good : Good t) {v w v' w' : Val} {x1 x2 : BitVec 32} (h1 : Is t v' x1) (h2 : Is t w' x2) (ne : x1 ≠ x2) (goal : v' ≠ w' → v ≠ w) :
    (TreeTable.AreSame.loop1 t._cells t._large x1 x2).ifReturns fun step => match step with
      | .next s => ∃ v' w', Is t v' s.1 ∧ Is t w' s.2 ∧ s.1 ≠ s.2 ∧ (v' ≠ w' → v ≠ w)
      | .done r => r = false ∧ v ≠ w := by
  have size := good.size
  simp only [TreeTable.AreSame.loop1]
  cases kind h1 with
  | small n few is =>
    rw [is, not_slt (by omega), Bool.true_or, ite_eq_left rfl]
    refine ⟨rfl, goal fun e => ?_⟩
    subst e
    cases kind h2 with
    | small m few' is' => exact ne (is.trans is'.symm)
    | large => omega
  | large n k x many place few head e value =>
    rw [place_slt place, Bool.false_or]
    split
    · rename_i neg
      refine ⟨rfl, goal fun e => ?_⟩
      subst e
      cases kind h2 with
      | small m few' is' => omega
      | large _ _ _ _ place' => rw [place_slt place'] at neg; cases neg
    rename_i pos
    rw [ite_eq_left (lt_of_some head), getD_of head]
    split
    case isFalse => trivial
    cases kind h2 with
    | small m few' is' => subst is'; rw [not_slt (by omega)] at pos; exact absurd rfl pos
    | tree tag vs place' ht hn head' parts =>
      rw [getD_of head', head_slt ht hn, Bool.and_false, ite_eq_right (by decide)]
      split
      · rename_i e; exact (not_head ht hn few e.symm).elim
      · exact ⟨rfl, goal (by intro h; cases h)⟩
    | large m l y many' place' few' head' e' value' =>
      rw [getD_of head', not_slt few, not_slt few', Bool.and_true, ite_eq_left rfl, not_not_toNat few, not_not_toNat few']
      split
      case isFalse => trivial
      split
      case isFalse => trivial
      have a : t._large.getD k (BigInteger.of 0) = x := by simp [Array.getD_eq_getD_getElem?, e]
      have b : t._large.getD l (BigInteger.of 0) = y := by simp [Array.getD_eq_getD_getElem?, e']
      rw [a, b]
      split
      · trivial
      · rename_i no
        refine ⟨rfl, goal fun h => ?_⟩
        cases h
        exact no (by simp [BigInteger.eq, value, value'])
  | tree tag vs place ht hn head parts =>
    rw [place_slt place, Bool.false_or]
    split
    · rename_i neg
      refine ⟨rfl, goal fun e => ?_⟩
      subst e
      cases kind h2 with
      | tree _ _ place' => rw [place_slt place'] at neg; cases neg
    rename_i pos
    rw [ite_eq_left (lt_of_some head), getD_of head, head_slt ht hn, Bool.false_and]
    split
    case isFalse => trivial
    rw [ite_eq_right (by decide)]
    cases kind h2 with
    | small m few' is' => subst is'; rw [not_slt (by omega)] at pos; exact absurd rfl pos
    | large m l y many' place' few' head' e' value' =>
      rw [getD_of head']
      split
      · rename_i e; exact (not_head ht hn few' e).elim
      · exact ⟨rfl, goal (by intro h; cases h)⟩
    | tree tag' ws place' ht' hn' head' parts' =>
      rw [getD_of head']
      split
      case isFalse no =>
        exact ⟨rfl, goal fun h => by cases h; exact no rfl⟩
      rename_i e
      obtain ⟨rfl, len⟩ := head_eq ht ht' hn hn' e
      refine loop_ifReturns (fun (x : BitVec 32) => x.toNat ≤ vs.length) (by simp) ?_
      intro x le
      simp only [TreeTable.AreSame.loop1.loop1]
      rw [head_count ht hn, slt_of (by omega) (by rw [toNat_ofNat (by omega)]; omega), toNat_ofNat (by omega)]
      by_cases lt : x.toNat < vs.length
      · obtain ⟨c, c1, c2⟩ := parts _ lt
        obtain ⟨d, d1, d2⟩ := parts' x.toNat (by omega)
        have p1 : (x1 + 2#32 + x).toNat = x1.toNat + 2 + x.toNat := by rw [BitVec.toNat_add, add_small x1 2 place (by decide)]; omega
        have p2 : (x2 + 2#32 + x).toNat = x2.toNat + 2 + x.toNat := by rw [BitVec.toNat_add, add_small x2 2 place' (by decide)]; omega
        rw [p1, p2, getD_of c1, getD_of d1, decide_eq_true lt, decide_eq_true (lt_of_some c1), decide_eq_true (lt_of_some d1)]
        simp only [ite_true]
        split
        · show (x + 1#32).toNat ≤ _
          rw [add_small x 1 (by omega) (by decide)]; omega
        · rename_i no
          refine ⟨vs[x.toNat], ws[x.toNat]'(by omega), c2, d2, no, fun differ => goal fun h => ?_⟩
          cases h; exact differ rfl
      · rw [decide_eq_false lt]
        simp only [Bool.false_eq_true, ite_false]
        trivial

theorem areSame_ok {t : TreeTable} (good : Good t) {v w : Val} {i j : BitVec 32} (h : Is t v i) (g : Is t w j) : (t.AreSame i j).ifReturns fun r => r = true ↔ v = w := by
  simp only [TreeTable.AreSame]
  split
  · rename_i e; subst e; exact ⟨fun _ => At.same h g, fun _ => rfl⟩
  · rename_i ne
    refine loop_ifReturns (fun (s : BitVec 32 × BitVec 32) => ∃ v' w', Is t v' s.1 ∧ Is t w' s.2 ∧ s.1 ≠ s.2 ∧ (v' ≠ w' → v ≠ w)) ⟨v, w, h, g, ne, id⟩ ?_
    rintro ⟨x1, x2⟩ ⟨v', w', h1, h2, ne, goal⟩
    refine Outcome.ifReturns_mono (same_step good h1 h2 ne goal) fun step ok => ?_
    cases step with
    | next s => exact ok
    | done r => obtain ⟨rfl, no⟩ := ok; exact ⟨(by intro h; cases h), fun h => (no h).elim⟩
end Loop
