-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Cells
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! What the methods of the table of values do. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

def view (t : TreeTable) : Nat → Option (BitVec 32) := fun p => if p < t._end.toNat then t._cells[p]? else none
def large (t : TreeTable) : Nat → Option BigInteger := fun k => t._large[k]?
/-- `i` stands for this value in the table. -/
def Is (t : TreeTable) (v : Val) (i : BitVec 32) : Prop := At (view t) (large t) v i

def low (hint : BitVec 64) : BitVec 32 := (hint &&& 4294967295#64).setWidth 32
theorem low_of (hash made : BitVec 32) : low ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64) = made := by
  unfold low
  apply BitVec.eq_of_toNat_eq
  have e : (4294967295#64).toNat = 2 ^ 32 - 1 := rfl
  have a : (hash.setWidth 64 <<< 32#32).toNat = hash.toNat * 2 ^ 32 := by
    show (hash.setWidth 64 <<< (32#32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth]; simp; omega
  have b : (made.setWidth 64).toNat = made.toNat := by rw [BitVec.toNat_setWidth]; omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_or, e, Nat.and_two_pow_sub_one_eq_mod, a, b, Nat.or_mod_two_pow]
  have : hash.toNat * 2 ^ 32 % 2 ^ 32 = 0 := by omega
  rw [this, Nat.zero_or]; omega

theorem shifted_or {tag count : BitVec 32} (g : count.toNat < 256) : (tag <<< 8#32) ||| count = (tag <<< 8#32) + count := by
  apply BitVec.eq_of_toNat_eq
  have a : (tag <<< 8#32).toNat = (tag.toNat % 2 ^ 24) <<< 8 := by
    show (tag <<< (8#32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; simp; omega
  rw [BitVec.toNat_or, BitVec.toNat_add, a, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

theorem shift_small {h : BitVec 32} (small : h.toNat < 2 ^ 31) : h.sshiftRight' 8#32 = h >>> 8#32 := by
  show h.sshiftRight (8#32).toNat = h >>> (8#32).toNat
  exact BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega)

theorem shift_neg {y : BitVec 32} (small : y.toNat < 2 ^ 31) : ((~~~y).sshiftRight' 8#32).slt 0#32 = true := by
  rw [BitVec.slt_zero_eq_msb]
  show ((~~~y).sshiftRight (8#32).toNat).msb = true
  rw [BitVec.msb_sshiftRight, BitVec.msb_not]
  have : y.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  simp [this]

theorem not_slt_not {x y : BitVec 32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) : (~~~x).slt (~~~y) = decide (y.toNat < x.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not, BitVec.toNat_not]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem inc_inj {f g : BitVec 32} (h : f + 1#32 = g + 1#32) : f = g := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add] at this
  apply BitVec.eq_of_toNat_eq
  simp at this; omega
theorem not_inc {x : BitVec 32} : ~~~(x + 1#32) + 1#32 = ~~~x := by
  rw [← BitVec.neg_eq_not_add, BitVec.neg_add, BitVec.not_eq_neg_add]

structure Good (t : TreeTable) : Prop where
  few : t._end.toNat ≤ 2 ^ 30 + 300
  size : t._cells.size < 2 ^ 31
  larges : t._large.size ≤ t._end.toNat
  slots : ∀ (k : Nat) (h : BitVec 64), t._slots[k]? = some h → h ≠ 0#64 → ∃ v, Is t v (low h)

/-- The values and large numbers that there were are there still. -/
structure Grows (t u : TreeTable) : Prop where
  cells : Sub (view t) (view u)
  larges : Sub (large t) (large u)
theorem Grows.refl (t : TreeTable) : Grows t t := ⟨fun _ _ h => h, fun _ _ h => h⟩
theorem Grows.trans {a b c : TreeTable} (h : Grows a b) (g : Grows b c) : Grows a c := ⟨fun p c h' => g.cells _ _ (h.cells p c h'), fun p c h' => g.larges _ _ (h.larges p c h')⟩
theorem Grows.is {t u : TreeTable} (h : Grows t u) {v : Val} {i : BitVec 32} (a : Is t v i) : Is u v i := At.more h.cells h.larges a

/-- A call gives a number for this value. -/
structure Made (t : TreeTable) (v : Val) (r : BitVec 32 × TreeTable) : Prop where
  good : Good r.2
  grows : Grows t r.2
  is : Is r.2 v r.1

/-! ### Remembering where a value is -/

/-- Only the hints change. -/
structure SameCells (t u : TreeTable) : Prop where
  cells : u._cells = t._cells
  ends : u._end = t._end
  larges : u._large = t._large
theorem SameCells.is {t u : TreeTable} (h : SameCells t u) {v : Val} {i : BitVec 32} : Is u v i ↔ Is t v i := by
  have a : view u = view t := by unfold view; rw [h.cells, h.ends]
  have b : large u = large t := by unfold large; rw [h.larges]
  rw [Is, Is, a, b]

def Hints (t : TreeTable) (slots : Array (BitVec 64)) : Prop := ∀ (k : Nat) (h : BitVec 64), slots[k]? = some h → h ≠ 0#64 → ∃ v, Is t v (low h)
theorem Hints.set {t : TreeTable} {slots : Array (BitVec 64)} (s : Hints t slots) {k : Nat} {x : BitVec 64} (h : x = 0#64 ∨ ∃ v, Is t v (low x)) : Hints t (slots.setIfInBounds k x) := by
  intro j y e ne
  simp only [Array.getElem?_setIfInBounds] at e
  split at e
  · split at e
    · cases e; exact h.resolve_left ne
    · cases e
  · exact s j y e ne

theorem makeRoom_ok (t : TreeTable) (s : Hints t t._slots) : t.MakeRoom.ifReturns fun u => SameCells t u ∧ Hints t u._slots := by
  simp only [TreeTable.MakeRoom]
  split; · trivial
  refine loop_ifReturns (fun s => Hints t s.2) (by intro k h e ne; simp [Array.getElem?_replicate] at e; exact absurd e.2.symm ne) ?_
  rintro ⟨i, slots⟩ hs
  simp only [TreeTable.MakeRoom.loop1]
  split
  · split
    case isFalse => trivial
    rename_i inside
    split
    · exact hs
    rename_i ne
    refine loop_ifReturns (fun _ => True) trivial ?_
    rintro ⟨slot, tries⟩ -
    simp only [TreeTable.MakeRoom.loop1.loop1]
    have done : Hints t (slots.setIfInBounds slot.toNat (t._slots.getD i.toNat 0#64)) := hs.set (.inr (s _ _ (getElem?_of_getD inside _) ne))
    split
    · split <;> first | exact done | trivial
    split
    · split
      · first | exact done | (split <;> first | exact done | trivial)
      · trivial
    · trivial
  · exact ⟨⟨rfl, rfl, rfl⟩, hs⟩

theorem remember_ok (t : TreeTable) (s : Hints t t._slots) (hash made : BitVec 32) (h : ∃ v, Is t v made) : (t.Remember hash made).ifReturns fun u => SameCells t u ∧ Hints t u._slots := by
  simp only [TreeTable.Remember]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨slot, tries⟩ -
  have done : Hints t (t._slots.setIfInBounds slot.toNat ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64)) := s.set (.inr (by rw [low_of]; exact h))
  have last (claim : Step (BitVec 32 × BitVec 32) TreeTable → Prop) (ok : ∀ u, SameCells t u ∧ Hints t u._slots → claim (.done u)) :
      (if (BitVec.ofNat 32 t._slots.size).slt ((t._count + 1#32) * 2#32) then
        (TreeTable.MakeRoom { t with _slots := t._slots.setIfInBounds slot.toNat ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64), _count := t._count + 1#32 }).bind fun (r1 : TreeTable) => .value (.done r1)
      else .value (.done { t with _slots := t._slots.setIfInBounds slot.toNat ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64), _count := t._count + 1#32 }) : Outcome (Step (BitVec 32 × BitVec 32) TreeTable)).ifReturns claim := by
    split
    · simp only [Outcome.bind_ifReturns]
      exact Outcome.ifReturns_mono (makeRoom_ok { t with _slots := t._slots.setIfInBounds slot.toNat ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64), _count := t._count + 1#32 } done) fun u ⟨a, b⟩ => ok _ ⟨⟨a.cells, a.ends, a.larges⟩, b⟩
    · exact ok _ ⟨⟨rfl, rfl, rfl⟩, done⟩
  simp only [TreeTable.Remember.loop1]
  split
  · split
    · exact last _ fun _ h => h
    · trivial
  split
  · split
    · exact last _ fun _ h => h
    · trivial
  · trivial

/-! ### A place for a new value -/

/-- An array of twice the size with the same beginning. -/
theorem grown (a : Array (BitVec 32)) : (copy a 0 (Array.replicate (a.size * 2) 0#32) 0 a.size).size = a.size * 2 ∧
    ∀ (p : Nat) (c : BitVec 32), a[p]? = some c → (copy a 0 (Array.replicate (a.size * 2) 0#32) 0 a.size)[p]? = some c := by
  have size : (copy a 0 (Array.replicate (a.size * 2) 0#32) 0 a.size).size = a.size * 2 := by rw [size_copy _ _ _ _ _ (by omega) (by simp; omega)]; simp
  refine ⟨size, fun p c e => ?_⟩
  obtain ⟨inside, e'⟩ := Array.getElem?_eq_some_iff.mp e
  rw [getElem?_of_getD (by rw [size]; omega) 0#32, getD_copy_inside _ _ _ _ _ _ _ (by omega) (by simp; omega) (by omega) (by omega)]
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [← getElem?_of_getD inside, e]

theorem reserve_ok {t : TreeTable} (good : Good t) (count : BitVec 32) (small : count.toNat < 256) :
    (t.Reserve count).ifReturns fun r => r.1 = t._end ∧ t._end.toNat ≤ 2 ^ 30 ∧ r.2._end.toNat = t._end.toNat + count.toNat + 2 ∧ r.2._slots = t._slots ∧ r.2._large = t._large ∧ r.2._cells.size < 2 ^ 31 ∧
      ∀ p, p < t._end.toNat → ∀ c, t._cells[p]? = some c → r.2._cells[p]? = some c := by
  have few := good.few
  have size := good.size
  simp only [TreeTable.Reserve]
  split; · trivial
  rename_i room
  rw [slt_of (by decide) (by omega)] at room
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq, Nat.not_lt] at room
  have ends : (t._end + count + 2#32).toNat = t._end.toNat + count.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
  split
  · split; · trivial
    rename_i pos
    split; · trivial
    have all : (BitVec.ofNat 32 t._cells.size).toNat = t._cells.size := toNat_ofNat (by omega)
    simp only [Outcome.value_ifReturns, all]
    rw [slt_zero] at pos
    have twice : (BitVec.ofNat 32 t._cells.size * 2#32).toNat = t._cells.size * 2 := by rw [BitVec.toNat_mul, all]; simp; omega
    simp only [decide_eq_true_eq, Nat.not_le, twice] at pos
    simp only [twice, BitVec.toNat_ofNat, Nat.zero_mod]
    exact ⟨trivial, room, ends, trivial, trivial, by rw [(grown _).1]; exact pos, fun p _ c e => (grown _).2 p c e⟩
  · exact ⟨rfl, room, ends, rfl, rfl, size, fun _ _ _ h => h⟩

/-- The cells of a new tree are written, and what there was is kept. -/
theorem new_tree {t u : TreeTable} (good : Good t) (room : t._end.toNat ≤ 2 ^ 30) {tag : Nat} {vs : List Val} (ht : tag < 2 ^ 22) (hn : vs.length < 256)
    (ends : u._end.toNat = t._end.toNat + vs.length + 2) (size : u._cells.size < 2 ^ 31) (larges : u._large = t._large) (slots : u._slots = t._slots)
    (keeps : ∀ p, p < t._end.toNat → ∀ c, t._cells[p]? = some c → u._cells[p]? = some c)
    (c0 : u._cells[t._end.toNat]? = some (BitVec.ofNat 32 (tag * 256 + vs.length))) (c1 : u._cells[t._end.toNat + 1]? = some (known (.con tag vs)))
    (parts : ∀ (V : Nat → Option (BitVec 32)), Sub (view t) V → (∀ i, i < vs.length → V (t._end.toNat + 2 + i) = u._cells[t._end.toNat + 2 + i]?) → Cells V (large t) vs (t._end.toNat + 2)) :
    Grows t u ∧ Is u (.con tag vs) t._end ∧ Hints u u._slots ∧ u._large.size ≤ u._end.toNat ∧ u._end.toNat ≤ 2 ^ 30 + 300 := by
  have sub : Sub (view t) (view u) := by
    intro p c e
    simp only [view] at *
    split at e
    · rename_i h; rw [ite_eq_left (by omega)]; exact keeps p h c e
    · cases e
  have grows : Grows t u := ⟨sub, by intro k b e; simp only [large, larges] at *; exact e⟩
  have here (p : Nat) (h : p < u._end.toNat) : view u p = u._cells[p]? := by simp only [view]; rw [ite_eq_left h]
  have l : large u = large t := by unfold large; rw [larges]
  refine ⟨grows, ?_, ?_, by rw [larges]; have := good.larges; omega, by omega⟩
  · rw [Is, l]
    simp only [At]
    exact ⟨by omega, ht, hn, by rw [here _ (by omega)]; exact c0, by rw [here _ (by omega)]; exact c1, parts _ sub fun i h => here _ (by omega)⟩
  · intro k h e ne
    rw [slots] at e
    exact (good.slots k h e ne).imp fun _ a => grows.is a

theorem remember_made {t u : TreeTable} {v : Val} {i : BitVec 32} (grows : Grows t u) (is : Is u v i) (hints : Hints u u._slots) (l : u._large.size ≤ u._end.toNat) (few : u._end.toNat ≤ 2 ^ 30 + 300) (size : u._cells.size < 2 ^ 31) (hash : BitVec 32) :
    (u.Remember hash i).ifReturns fun w => Made t v (i, w) := by
  refine Outcome.ifReturns_mono (remember_ok u hints hash i ⟨v, is⟩) fun w ⟨same, h⟩ => ?_
  have a : view w = view u := by unfold view; rw [same.cells, same.ends]
  have b : large w = large u := by unfold large; rw [same.larges]
  exact ⟨⟨by rw [same.ends]; exact few, by rw [same.cells]; exact size, by rw [same.ends, same.larges]; exact l, fun k x e ne => (h k x e ne).imp fun _ c => same.is.mpr c⟩, ⟨a ▸ grows.cells, b ▸ grows.larges⟩, same.is.mpr is⟩
end Loop
