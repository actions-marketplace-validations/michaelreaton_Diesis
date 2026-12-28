-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import NewRunner
import Compiled
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner Machine)

/-!
# What the machine has given

It takes a number of 32 bits for a value only if it stands for one: a bit says that the machine has given it.
-/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- The bit for this value is set. -/
def Marked (g : Array (BitVec 32)) (i : BitVec 32) : Prop := ∃ w, g[i.toNat / 32]? = some w ∧ w.getLsbD (i.toNat % 32) = true
/-- Everything marked stands for a value. -/
def Marks (t : TreeTable) (g : Array (BitVec 32)) : Prop := ∀ i, i.toNat < 2 ^ 31 → Marked g i → ∃ v, Is t v i

theorem Marks.more {t u : TreeTable} {g : Array (BitVec 32)} (h : Marks t g) (more : Grows t u) : Marks u g := fun i l m => (h i l m).imp fun _ => more.is

theorem word_of {i : BitVec 32} (h : i.toNat < 2 ^ 31) : (i.sshiftRight' 5#32).toNat = i.toNat / 32 := by
  show (i.sshiftRight 5).toNat = _
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem bit_of (i : BitVec 32) : ((i &&& 31#32) &&& 31#32).toNat = i.toNat % 32 := by
  rw [BitVec.and_assoc, show (31#32 &&& 31#32) = 31#32 from by decide, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem getLsbD_set (w : BitVec 32) (k : BitVec 32) (j : Nat) (h : (w ||| (1#32 <<< k)).getLsbD j = true) : w.getLsbD j = true ∨ j = k.toNat := by
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at h
  refine h.imp id fun h => ?_
  change (1#32 <<< k.toNat).getLsbD j = true at h
  rw [BitVec.getLsbD_shiftLeft] at h
  simp at h; omega

theorem test_bit (w k : BitVec 32) (h : ¬((w >>> k) &&& 1#32) = 0#32) : w.getLsbD k.toNat = true := by
  by_cases e : w.getLsbD k.toNat = true
  · exact e
  · refine absurd ?_ h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (w >>> k.toNat &&& 1#32).getLsbD i = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases z : i = 0
    · subst z; simp at e ⊢; simp [e]
    · simp [BitVec.getLsbD_one, z]

/-- Marking one more value. -/
theorem Marks.set {t : TreeTable} {g : Array (BitVec 32)} (h : Marks t g) {i : BitVec 32} (small : i.toNat < 2 ^ 31) {v : Val} (is : Is t v i) :
    Marks t (g.setIfInBounds (i.toNat / 32) (g.getD (i.toNat / 32) 0#32 ||| (1#32 <<< ((i &&& 31#32) &&& 31#32)))) := by
  rintro j lj ⟨w, e, b⟩
  by_cases same : i.toNat / 32 = j.toNat / 32
  · by_cases inside : i.toNat / 32 < g.size
    · rw [← same, Array.getElem?_setIfInBounds_self_of_lt inside] at e
      have e := Option.some.inj e
      rw [← e] at b
      rcases getLsbD_set (g.getD (i.toNat / 32) 0#32) ((i &&& 31#32) &&& 31#32) (j.toNat % 32) b with b | b
      · exact h j lj ⟨_, by rw [← same]; exact getElem?_of_getD inside 0#32, b⟩
      · rw [bit_of] at b
        have : j = i := by apply BitVec.eq_of_toNat_eq; omega
        subst this; exact ⟨v, is⟩
    · exact h j lj ⟨w, by rw [← same] at e; rw [← same]; rw [Array.getElem?_eq_none (by simpa using inside)] at e; exact nomatch e, b⟩
  · rw [Array.getElem?_setIfInBounds_ne same] at e
    exact h j lj ⟨w, e, b⟩

theorem give_ok {m : Compiled.Diesis.Largo.Machine} (marks : Marks m._runner._trees m._given) {v : Val} {i : BitVec 32} (is : Is m._runner._trees v i) :
    (m.Give i).ifReturns fun x => x.1 = i ∧ ∃ g, x.2 = { m with _given := g } ∧ Marks m._runner._trees g := by
  unfold Compiled.Diesis.Largo.Machine.Give
  refine ite_ok (fun _ => ⟨rfl, m._given, rfl, marks⟩) fun pos => ?_
  have pos : i.toNat < 2 ^ 31 := by rw [slt_zero] at pos; simpa using pos
  extract_lets v1 next1 v2 v3 v4
  have w : v1.toNat = i.toNat / 32 := word_of pos
  have next (g : Array (BitVec 32)) (h : Marks m._runner._trees g) : (next1 g).ifReturns fun x => x.1 = i ∧ ∃ g, x.2 = { m with _given := g } ∧ Marks m._runner._trees g := by
    refine ite_ok (fun _ => ⟨rfl, _, rfl, ?_⟩) fun _ => trivial
    rw [w]; exact h.set pos is
  refine ite_ok (fun _ => next _ marks) fun _ => ?_
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine ite_ok (fun _ => trivial) fun room => next _ ?_
  have v3n : v3.toNat < 2 ^ 32 := v3.isLt
  have v4n : v4.size = v3.toNat := by simp [v4]
  have v2n : v2.toNat ≤ m._given.size := by simp only [v2, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have room : v2.toNat ≤ v3.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, v4n, Nat.mod_eq_of_lt v3n] at room; omega
  rintro j lj ⟨x, e, b⟩
  have old := getD_of (d := 0#32) e
  by_cases l : j.toNat / 32 < v2.toNat
  · rw [getD_copy_inside m._given (0#32).toNat v4 (0#32).toNat v2.toNat (j.toNat / 32) 0#32 (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega) (Nat.zero_le _) (by show _ < 0 + _; omega)] at old
    refine marks j lj ⟨x, ?_, b⟩
    rw [← old]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.sub_zero]; exact getElem?_of_getD (by omega) 0#32
  · rw [getD_copy_outside m._given (0#32).toNat v4 (0#32).toNat v2.toNat (j.toNat / 32) 0#32 (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega) (.inr (by show 0 + _ ≤ _; omega))] at old
    have : x = 0#32 := by rw [← old]; simp [v4, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    subst this; simp at b

theorem take_ok {m : Compiled.Diesis.Largo.Machine} (marks : Marks m._runner._trees m._given) (i : BitVec 32) : (m.Take i).ifReturns fun j => j = i ∧ ∃ v, Is m._runner._trees v i := by
  unfold Compiled.Diesis.Largo.Machine.Take
  extract_lets next1 v1
  refine ite_ok (fun neg => ?_) fun pos => ?_
  · refine ite_ok (fun _ => trivial) fun small => ⟨rfl, .num (~~~i).toNat, ?_⟩
    rw [slt_zero, decide_eq_true_eq] at neg
    have big : (~~~i).toNat < 2 ^ 31 := by rw [BitVec.toNat_not]; omega
    simp only [Bool.not_eq_true', Bool.not_eq_false] at small
    rw [slt_of big (by decide), decide_eq_true_eq] at small
    have := small_is m._runner._trees (x := ~~~i) (n := (~~~i).toNat) rfl small
    rwa [BitVec.not_not] at this
  · have pos : i.toNat < 2 ^ 31 := by rw [slt_zero] at pos; simpa using pos
    refine ite_ok (fun inside => ?_) fun _ => trivial
    refine ite_ok (fun _ => trivial) fun set => ⟨rfl, marks i pos ⟨m._given.getD (i.toNat / 32) 0#32, ?_, ?_⟩⟩
    · rw [← word_of pos]; exact getElem?_of_getD inside 0#32
    · have := test_bit (m._given.getD (i.sshiftRight' 5#32).toNat 0#32) ((i &&& 31#32) &&& 31#32) (fun e => set (decide_eq_true e))
      rw [bit_of] at this; rw [← word_of pos]; exact this
end Loop
