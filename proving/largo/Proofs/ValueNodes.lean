-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetBits
import Language
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
Which value a number in the table stands for, and what is true of every table of values.
-/

namespace Machine

theorem slt_of {x y : BitVec 32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) : x.slt y = decide (x.toNat < y.toNat) :=
  slt_small x y (by omega) (by omega)
theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem getElem?_prefix {α : Type} {a b : Array α} (h : a.toList <+: b.toList) {i : Nat} {x : α} (hi : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨l, e⟩ := h
  have : b = a ++ l.toArray := by apply Array.toList_inj.mp; simp [← e]
  subst this
  rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hi).1, hi]
theorem getElem?_of_getD {α : Type} {a : Array α} {i : Nat} (h : i < a.size) (d : α) : a[i]? = some (a.getD i d) := by simp [Array.getD, h]
theorem last_toNat {n : Nat} (h : n < 2 ^ 28) : (BitVec.ofNat 32 (n + 1) - 1#32).toNat = n := by
  rw [BitVec.toNat_sub, toNat_ofNat (by omega)]; simp; omega

def IsList (n : ValueNode) : Prop := n.Kind = 2#32 ∨ n.Kind = 3#32

/-- The value that these parts make. A list stands for the tree with the tag zero that it is the branches of. -/
inductive Is (N : Array ValueNode) : ValueNode → Val → Prop
  | number {n} {m : Nat} : n.Kind = 0#32 → n.Number.value = (m : Int) → Is N n (.num m)
  | tree {n l vs} : n.Kind = 1#32 → n.First.toNat < 2 ^ 31 → N[n.Second.toNat]? = some l → IsList l → Is N l (.con 0 vs) → Is N n (.con n.First.toNat vs)
  | nothing {n} : n.Kind = 2#32 → Is N n (.con 0 [])
  | listed {n a l v vs} : n.Kind = 3#32 → N[n.First.toNat]? = some a → Is N a v → N[n.Second.toNat]? = some l → IsList l → Is N l (.con 0 vs) → Is N n (.con 0 (v :: vs))

/-- The number `i` stands for this value. -/
def At (N : Array ValueNode) (i : BitVec 32) (v : Val) : Prop := ∃ n, N[i.toNat]? = some n ∧ Is N n v
/-- The number `i` stands for this list. -/
def ListAt (N : Array ValueNode) (i : BitVec 32) (vs : List Val) : Prop := ∃ n, N[i.toNat]? = some n ∧ IsList n ∧ Is N n (.con 0 vs)
theorem ListAt.at {N : Array ValueNode} {i : BitVec 32} {vs : List Val} : ListAt N i vs → At N i (.con 0 vs) := fun ⟨n, e, _, is⟩ => ⟨n, e, is⟩

theorem Is.more {N M : Array ValueNode} (h : N.toList <+: M.toList) {n : ValueNode} {v : Val} (is : Is N n v) : Is M n v := by
  induction is with
  | number k e => exact .number k e
  | tree k s e z _ ih => exact .tree k s (getElem?_prefix h e) z ih
  | nothing k => exact .nothing k
  | listed k e _ f z _ ih1 ih2 => exact .listed k (getElem?_prefix h e) ih1 (getElem?_prefix h f) z ih2
theorem At.more {N M : Array ValueNode} (h : N.toList <+: M.toList) {i : BitVec 32} {v : Val} : At N i v → At M i v := fun ⟨n, e, is⟩ => ⟨n, getElem?_prefix h e, is.more h⟩

theorem Is.same {N : Array ValueNode} {n : ValueNode} {v w : Val} (a : Is N n v) (b : Is N n w) : v = w := by
  induction a generalizing w with
  | number k e => cases b with
    | number _ f => rw [e] at f; rw [Int.ofNat_inj.mp f]
    | _ k' => simp [k] at k'
  | tree k _ e _ _ ih => cases b with
    | tree _ _ f _ is => rw [e] at f; cases f; have := ih is; simp_all
    | _ k' => simp [k] at k'
  | nothing k => cases b with
    | nothing => rfl
    | _ k' => simp [k] at k'
  | listed k e _ f _ _ ih1 ih2 => cases b with
    | listed _ e' i f' _ j => rw [e] at e'; cases e'; rw [f] at f'; cases f'; have := ih1 i; have := ih2 j; simp_all
    | _ k' => simp [k] at k'
theorem At.same {N : Array ValueNode} {i : BitVec 32} {v w : Val} : At N i v → At N i w → v = w := by
  rintro ⟨n, e, a⟩ ⟨m, f, b⟩; rw [e] at f; cases f; exact a.same b

/-- A list stands for a tree with the tag zero. -/
theorem Is.list {N : Array ValueNode} {n : ValueNode} {v : Val} (a : Is N n v) (k : IsList n) : ∃ vs, v = .con 0 vs := by
  simp only [IsList] at k
  cases a with
  | number k' => simp [k'] at k
  | tree k' => simp [k'] at k
  | nothing => exact ⟨_, rfl⟩
  | listed => exact ⟨_, rfl⟩

theorem is_first {N : Array ValueNode} {n : ValueNode} {w : Val} (is : Is N n w) (k : n.Kind = 3#32) : ∃ v vs, w = .con 0 (v :: vs) ∧ At N n.First v ∧ ListAt N n.Second vs := by
  cases is with | listed _ a b c z d => exact ⟨_, _, rfl, ⟨_, a, b⟩, _, c, z, d⟩ | _ => simp_all
theorem is_nothing {N : Array ValueNode} {n : ValueNode} {w : Val} (is : Is N n w) (k : n.Kind = 2#32) : w = .con 0 [] := by
  cases is <;> simp_all

/-- What is true of a table of values after every call. -/
structure GoodValues (t : ValueTable) : Prop where
  few : t._nodes.size ≤ 2 ^ 28
  each : ∀ (i : BitVec 32), i.toNat < t._nodes.size → ∃ v, At t._nodes i v

/-- What a call that makes a value leaves behind: the table is good, every number in it means what it did, and the one that is returned stands for this value. -/
structure GivesValue (t : ValueTable) (r : BitVec 32 × ValueTable) (v : Val) : Prop where
  good : GoodValues r.2
  keeps : t._nodes.toList <+: r.2._nodes.toList
  is : At r.2._nodes r.1 v

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- What a search finds are these parts. -/
theorem find_right (t : ValueTable) (node : ValueNode) :
    (t.Find node).ifReturns fun r => r.slt 0#32 = false → t._nodes[r.toNat]? = some node := by
  simp only [ValueTable.Find, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (claim := fun _ => True) (by cases ValueTable.Hash node <;> trivial) fun h _ => ?_
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, place⟩ -
  simp only [ValueTable.Find.loop1]
  split; · simp only [Outcome.value_ifReturns]; intro h; exact absurd h (by decide)
  split
  case isFalse => trivial
  split; · simp only [Outcome.value_ifReturns]; intro h; exact absurd h (by decide)
  split
  case isFalse => trivial
  rename_i inside
  split
  case isFalse => trivial
  rename_i same
  simp only [Outcome.value_ifReturns]
  intro _
  simp only [Bool.and_eq_true, decide_eq_true_eq, BigInteger.eq] at same
  rw [getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }]
  obtain ⟨a, b, c, d⟩ := same
  congr 1
  generalize t._nodes.getD _ { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 } = x at a b c d
  cases x; cases node; simp only at a b c d
  subst a b c; rw [BigInteger.ext d]

theorem remember_keeps (t : ValueTable) (number : BitVec 32) : (t.Remember number).ifReturns fun u => u._nodes = t._nodes := by
  simp only [ValueTable.Remember]
  split
  case isFalse => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (claim := fun _ => True) (by cases ValueTable.Hash _ <;> trivial) fun h _ => ?_
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, place⟩ -
  simp only [ValueTable.Remember.loop1]
  split; · exact rfl
  split
  case isFalse => trivial
  split
  · exact rfl
  · trivial

theorem makeRoom_keeps (t : ValueTable) : t.MakeRoom.ifReturns fun u => u._nodes = t._nodes := by
  simp only [ValueTable.MakeRoom]
  split; · trivial
  refine loop_ifReturns (fun s => s.2.1 = t._nodes) rfl ?_
  rintro ⟨i, N, Q⟩ hN
  simp only at hN
  simp only [ValueTable.MakeRoom.loop1]
  split
  · simp only [Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (remember_keeps _ i) fun u a => a.trans hN
  · exact hN

theorem pushed_good {t : ValueTable} (good : GoodValues t) {n : ValueNode} {v : Val} (is : Is t._nodes n v) (room : t._nodes.size < 2 ^ 28) (places : Array (BitVec 32)) :
    GivesValue t (BitVec.ofNat 32 (t._nodes.size + 1) - 1#32, ⟨t._nodes.push n, places⟩) v := by
  have before : t._nodes.toList <+: (t._nodes.push n).toList := by simp
  have here : At (t._nodes.push n) (BitVec.ofNat 32 (t._nodes.size + 1) - 1#32) v := ⟨n, by rw [last_toNat room]; simp, is.more before⟩
  refine ⟨⟨by simp; omega, fun i hi => ?_⟩, before, here⟩
  simp only [Array.size_push] at hi
  by_cases old : i.toNat < t._nodes.size
  · exact (good.each i old).imp fun _ => At.more before
  · have : i = BitVec.ofNat 32 (t._nodes.size + 1) - 1#32 := BitVec.eq_of_toNat_eq (by rw [last_toNat room]; omega)
    exact ⟨v, this ▸ here⟩

theorem enter_gives {t : ValueTable} (good : GoodValues t) {n : ValueNode} {v : Val} (is : Is t._nodes n v) : (t.Enter n).ifReturns fun r => GivesValue t r v := by
  have few := good.few
  simp only [ValueTable.Enter, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (find_right t n) fun r found => ?_
  split
  case isFalse h => exact ⟨good, List.prefix_refl _, n, found (by simpa using h), is⟩
  split
  case isFalse => trivial
  rename_i room
  rw [slt_of (by rw [toNat_ofNat (by omega)]; omega) (by decide), toNat_ofNat (by omega)] at room
  simp only [decide_eq_true_eq] at room
  split <;> simp only [Outcome.bind_ifReturns]
  · refine Outcome.ifReturns_mono (makeRoom_keeps _) fun v a => ?_
    simp only [Outcome.value_ifReturns, a, Array.size_push]
    exact pushed_good good is (by simpa using room) v._places
  · refine Outcome.ifReturns_mono (remember_keeps _ _) fun v a => ?_
    simp only [Outcome.value_ifReturns, a, Array.size_push]
    exact pushed_good good is (by simpa using room) v._places

/-! ### Making a value -/

theorem number_gives {t : ValueTable} (good : GoodValues t) (n : BigInteger) :
    (t.Number n).ifReturns fun r => ∃ m : Nat, n.value = m ∧ GivesValue t r (.num m) := by
  simp only [ValueTable.Number]
  split; · trivial
  rename_i h
  have : 0 ≤ n.value := by
    apply Int.not_lt.mp; intro neg; apply h; simp only [BigInteger.sign, ite_eq_left neg]; decide
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le this
  exact Outcome.ifReturns_mono (enter_gives good (.number rfl e)) fun _ g => ⟨m, e, g⟩

theorem nothing_gives {t : ValueTable} (good : GoodValues t) : t.Nothing.ifReturns fun r => GivesValue t r (.con 0 []) := enter_gives good (.nothing rfl)

theorem requireList {t : ValueTable} (good : GoodValues t) (l : BitVec 32) : (t.RequireList l).ifReturns fun _ => ∃ vs, ListAt t._nodes l vs := by
  simp only [ValueTable.RequireList]
  split
  case isFalse => trivial
  rename_i inside
  split
  case isFalse => trivial
  rename_i k
  simp only [Bool.or_eq_true, decide_eq_true_eq] at k
  obtain ⟨v, n, e, is⟩ := good.each l inside
  have e' := e
  rw [getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }] at e
  rw [Option.some.inj e] at k
  obtain ⟨vs, rfl⟩ := is.list k
  exact ⟨vs, n, e', k, is⟩

theorem throwIfNegative (x : BitVec 32) : (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int x).ifReturns fun _ => x.toNat < 2 ^ 31 := by
  simp only [Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int, Compiled.System.Int32.IsNegative, Outcome.value_bind]
  split; · trivial
  rename_i h
  simp only [Outcome.value_ifReturns]
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond] at h
  simp at h; split at h <;> omega

theorem tree_gives {t : ValueTable} (good : GoodValues t) (tag l : BitVec 32) :
    (t.Tree tag l).ifReturns fun r => tag.toNat < 2 ^ 31 ∧ ∃ vs, ListAt t._nodes l vs ∧ GivesValue t r (.con tag.toNat vs) := by
  simp only [ValueTable.Tree, ValueNode.new, Outcome.value_bind, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (throwIfNegative tag) fun _ small => ?_
  refine Outcome.ifReturns_mono (requireList good l) fun _ ⟨vs, n, e, z, is⟩ => ?_
  exact Outcome.ifReturns_mono (enter_gives good (.tree rfl small e z is)) fun _ g => ⟨small, vs, ⟨n, e, z, is⟩, g⟩

theorem listed_gives {t : ValueTable} (good : GoodValues t) (a l : BitVec 32) :
    (t.Listed a l).ifReturns fun r => ∃ v vs, At t._nodes a v ∧ ListAt t._nodes l vs ∧ GivesValue t r (.con 0 (v :: vs)) := by
  have few := good.few
  simp only [ValueTable.Listed, ValueTable.Require, ValueNode.new, Outcome.value_bind, Outcome.bind_ifReturns]
  split; · trivial
  rename_i h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h
  have small : a.toNat < 2 ^ 31 := by
    have := h.1; simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond] at this; simp at this; split at this <;> omega
  have inside : a.toNat < t._nodes.size := by
    have := h.2; rw [slt_of small (by rw [toNat_ofNat (by omega)]; omega), toNat_ofNat (by omega)] at this; simpa using this
  obtain ⟨v, n, e, is⟩ := good.each a inside
  simp only [Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (requireList good l) fun _ ⟨vs, m, f, z, js⟩ => ?_
  exact Outcome.ifReturns_mono (enter_gives good (.listed rfl e is f z js)) fun _ g => ⟨v, vs, ⟨n, e, is⟩, ⟨m, f, z, js⟩, g⟩

theorem new_good : ValueTable.new.ifReturns fun t => GoodValues t ∧ t._nodes = #[] := ⟨⟨by simp, fun i h => by simp at h⟩, rfl⟩
end Machine
