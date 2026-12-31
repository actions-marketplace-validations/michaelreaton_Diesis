-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Returns
import OperationsOnValues
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! Every instruction keeps what is true of the loop. -/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop} {r : Runner}

/-- Only the place in the program changes. -/
theorem jump_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    {to : BitVec 32} (step : ∀ w, Rest C K D to.toNat l w → Rest C K D r._at.toNat l w) : State T0 C K D W0 { r with _at := to } :=
  go_on s.fixed ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, s.tables.stack, s.tables.index⟩ h rest rfl rfl rfl rfl (.refl _) (fun _ _ => rfl) h.top h.values rfl h.enough step

/-- The value that an operation has left goes on the frame. -/
theorem pushResult_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    {x : BitVec 32 × Runner} {claim : Val → Prop} (res : Result T0 K D r x claim) {to : BitVec 32} (step : ∀ v, claim v → ∀ w, Rest C K D to.toNat (l ++ [v]) w → Rest C K D r._at.toNat l w) :
    (x.2.Push x.1).ifReturns fun u => State T0 C K D W0 { u with _at := to } := by
  obtain ⟨t, a, v, e, tables, grows, is, c⟩ := res
  obtain ⟨i, u⟩ := x
  dsimp only at e tables is ⊢
  subst e
  exact push_ok s.fixed tables h rest rfl rfl rfl rfl rfl grows (fun _ _ => rfl) is (step v c)

theorem operate_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 8) : (r.Operate r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have p4 := add_small r._at 4 (by omega) (by decide)
  simp only [Runner.Operate]
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  split
  case isFalse => trivial
  rename_i i3
  have c1 := s.fixed.read i1
  have c2 := s.fixed.read i2
  have c3 := s.fixed.read i3
  rw [p1] at c1; rw [p2] at c2; rw [p3] at c3
  rw [p1, p2, p3, p4]
  generalize r._code.getD (r._at.toNat + 1) 0#32 = o at *
  generalize r._code.getD (r._at.toNat + 2) 0#32 = count at *
  generalize r._code.getD (r._at.toNat + 3) 0#32 = x at *
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getValue_ok s.tables h.top (by omega) h.values x) ?_
  rintro i ⟨v, ov, is⟩
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (calculateOne_ok is o) ?_
    rintro c ⟨w, hw, claim⟩
    have to : (r._at + 3#32 + 1#32).toNat = r._at.toNat + 3 + 1 := by rw [add_small _ 1 (by omega) (by decide), p3]
    refine push_ok s.fixed s.tables h rest rfl rfl rfl rfl rfl (.refl _) (fun _ _ => rfl) hw fun u x => ?_
    rw [to] at x
    obtain ⟨p, hp, hg⟩ := claim
    exact .prim op c1 c2 (.cons c3 ov .nil) hp hg x
  split
  case isFalse => trivial
  rename_i e; subst e
  split
  case isFalse => trivial
  rename_i i4
  have c4 := s.fixed.read (p := r._at + 4#32) (by rw [p4]; exact i4)
  rw [p4] at c4
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getValue_ok s.tables h.top (by omega) h.values _) ?_
  rintro j ⟨u, ou, js⟩
  refine Outcome.ifReturns_mono (calculateTwo_ok s.tables is js o) fun y res => ?_
  have to : (r._at + 3#32 + 2#32).toNat = r._at.toNat + 3 + 2 := by rw [add_small _ 2 (by omega) (by decide), p3]
  refine pushResult_ok s h rest res fun w claim u x => ?_
  obtain ⟨p, hp, hg⟩ := claim
  rw [to] at x
  exact .prim op c1 c2 (.cons c3 ov (.cons c4 ou .nil)) hp hg x

theorem ifSame_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 10) : (r.IfSame r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have p4 := add_small r._at 4 (by omega) (by decide)
  have value := getValue_ok s.tables h.top (by omega) h.values
  simp only [Runner.IfSame]
  split
  case isFalse => trivial
  rename_i i3
  split
  case isFalse => trivial
  rename_i i1
  have c1 := s.fixed.read i1
  have c3 := s.fixed.read i3
  rw [p1] at c1 ⊢
  rw [p3] at c3 ⊢
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (value _) ?_
  rintro a ⟨v, ov, va⟩
  split
  case isFalse => trivial
  rename_i i2
  have c2 := s.fixed.read i2
  rw [p2] at c2 ⊢
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (value _) ?_
  rintro b ⟨u, ou, ub⟩
  refine Outcome.ifReturns_mono (areSame_ok s.tables.trees va ub) fun t ht => ?_
  cases t with
  | true =>
    cases ht.mp rfl
    exact jump_ok s h rest fun w x => .same (t := true) op c1 c2 c3 ov ou (.same v) (by simpa only [ite_true, p4] using x)
  | false => exact jump_ok s h rest fun w x => .same (t := false) op c1 c2 c3 ov ou (.other v u fun e => by have := ht.mpr e; cases this) (by simpa only [Bool.false_eq_true, ite_false] using x)

theorem ifLess_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 11) : (r.IfLess r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have p4 := add_small r._at 4 (by omega) (by decide)
  have value := getValue_ok s.tables h.top (by omega) h.values
  simp only [Runner.IfLess]
  split
  case isFalse => trivial
  rename_i i3
  split
  case isFalse => trivial
  rename_i i1
  have c1 := s.fixed.read i1
  have c3 := s.fixed.read i3
  rw [p1] at c1 ⊢
  rw [p3] at c3 ⊢
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (value _) ?_
  rintro a ⟨v, ov, va⟩
  split
  case isFalse => trivial
  rename_i i2
  have c2 := s.fixed.read i2
  rw [p2] at c2 ⊢
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (value _) ?_
  rintro b ⟨u, ou, ub⟩
  refine Outcome.ifReturns_mono (isLess_ok rfl va ub) ?_
  rintro t ⟨n', m', rfl, rfl, e⟩
  cases t with
  | true => exact jump_ok s h rest fun w x => .less (t := true) op c1 c2 c3 ov ou (by rw [e]; exact .lt n' m') (by simpa only [ite_true, p4] using x)
  | false => exact jump_ok s h rest fun w x => .less (t := false) op c1 c2 c3 ov ou (by rw [e]; exact .lt n' m') (by simpa only [Bool.false_eq_true, ite_false] using x)

theorem step_ok (s : State T0 C K D W0 r) (going : r._frame ≠ 0#32) : r.Step.ifReturns (State T0 C K D W0) := by
  obtain ⟨g, n, l, W, h, rest⟩ := s.run.resolve_left fun h => going h.1
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  unfold Runner.Step
  refine ite_ok (fun i0 => ?_) fun _ => trivial
  have c0 := s.fixed.read i0
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have value := getValue_ok s.tables h.top (by omega) h.values
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact make_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact call_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact lastCall_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0
    refine ite_ok (fun i1 => ?_) fun _ => trivial
    have c1 := s.fixed.read (of_decide_eq_true i1)
    rw [p1] at c1
    simp only [Outcome.bind_ifReturns]
    rw [p1]
    refine Outcome.ifReturns_mono (value _) ?_
    rintro c ⟨v, o, is⟩
    exact return_ok s.fixed s.tables h is (rest v (.ret c0 c1 o))
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact match_ok s h rest i0 c0
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0
    refine ite_ok (fun i1 => ?_) fun _ => trivial
    have c1 := s.fixed.read (of_decide_eq_true i1)
    rw [p1] at c1 ⊢
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (value _) ?_
    rintro c ⟨v, o, is⟩
    have zero : Is r._trees (.num 0) 4294967295#32 := small_is _ (x := 0#32) rfl (by decide)
    refine ite_ok (fun z => ?_) fun nz => ite_ok (fun i2 => ?_) fun _ => trivial
    · subst z
      cases is.same zero
      exact jump_ok s h rest fun w x => .zero c0 c1 o (by rw [← p3]; exact x)
    · have c2 := s.fixed.read i2
      rw [p2] at c2 ⊢
      refine jump_ok s h rest fun w x => .more c0 c1 c2 o (fun z => nz ?_) x
      subst z
      cases kind is with
      | small _ _ e => exact e
      | large _ _ _ many => omega
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0
    refine ite_ok (fun i1 => ?_) fun _ => trivial
    have c1 := s.fixed.read (of_decide_eq_true i1)
    rw [p1] at c1 ⊢
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (value _) ?_
    rintro c ⟨v, o, is⟩
    refine Outcome.ifReturns_mono (before_ok s.tables is) ?_
    rintro y ⟨m, rfl, res⟩
    exact pushResult_ok s h rest res fun u e w x => by subst e; exact .before c0 c1 o (by rw [← p2]; exact x)
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact operate_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact join_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => ?_
  · rw [e] at c0; exact ifSame_ok s h rest i0 c0
  refine ite_ok (fun e => ?_) fun _ => trivial
  rw [e] at c0; exact ifLess_ok s h rest i0 c0
end Loop
