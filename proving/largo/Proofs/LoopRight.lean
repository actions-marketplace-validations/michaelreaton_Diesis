-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Instructions
import ComparedNumbers
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-!
# What the loop returns is what the program gives

`run_ok`: if the numbers in the object are a program (`Fixed`) and its tables are in order (`Tables`), then `Run(function, values)` returns the number of a value that the function gives for these values, or throws, or does not end.
-/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop} {r : Runner}

theorem begin_ok (fixed : Fixed C K D r) (tables : Tables T0 K D r) {f : BitVec 32} {values : Array (BitVec 32)} {vs : List Val} (args : Listed r._trees values 0 vs) (len : vs.length = values.size) (count : r._counts[f.toNat]? = some (BitVec.ofNat 32 values.size)) (few : values.size < 256) :
    (r.Begin f values).ifReturns (State T0 C K D (D f.toNat vs)) := by
  have st := tables.stack
  have vn : (BitVec.ofNat 32 values.size).toNat = values.size := toNat_ofNat (by omega)
  simp only [Runner.Begin]
  refine loop_ifReturns (fun (x : BitVec 32 × Array (BitVec 32)) => x.2.size = r._stack.size ∧ x.1.toNat ≤ values.size ∧ ∀ j, j < x.1.toNat → x.2[4 + j]? = values[j]?) ⟨rfl, by simp, by simp⟩ ?_
  rintro ⟨x, s⟩ ⟨size, le, done⟩
  dsimp only at size le done ⊢
  simp only [Runner.Begin.loop1]
  split
  · rename_i lt
    obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    have p1 : (4#32 + x).toNat = 4 + x.toNat := by rw [BitVec.toNat_add]; simp; omega
    rw [p1]
    split
    case isFalse => trivial
    rename_i i1
    split
    case isFalse => trivial
    rename_i i2
    refine ⟨by simpa using size, by dsimp only; omega, fun j k => ?_⟩
    dsimp only at k ⊢
    by_cases e : j = x.toNat
    · subst e; rw [getElem?_of_getD i1 0#32]; simp [i2]
    · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact done j (by omega)
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    split
    case isFalse => trivial
    rename_i i3
    split
    case isFalse => trivial
    rename_i i4
    have three : (3#32).toNat = 3 := rfl
    have four : (4#32).toNat = 4 := rfl
    rw [three] at i3 ⊢
    have all : vs.take (BitVec.ofNat 32 values.size).toNat = vs := by rw [vn, ← len, List.take_length]
    refine ⟨fixed.of_same rfl rfl rfl, ⟨tables.constants, tables.trees, tables.old, tables.answers, by simp only [Array.size_setIfInBounds]; omega, tables.index⟩, .inr ⟨f, _, vs, D f.toNat vs, ⟨Nat.le_refl 4, ?_, count, by omega, ?_, ?_, .bottom, by rw [all]; exact fun _ h => h⟩, ?_⟩⟩
    · show (s.setIfInBounds 3 f)[3]? = some f
      simp [i3]
    · show (4#32 + BitVec.ofNat 32 values.size).toNat = 4 + vs.length
      rw [BitVec.toNat_add, vn, four]; omega
    · intro j k
      show ∃ c, (s.setIfInBounds 3 f)[4 + j]? = some c ∧ _
      rw [Array.getElem?_setIfInBounds_ne (by omega), done j (by omega)]
      simpa using args j k
    · rw [all]; exact fun w x => fixed.program _ _ _ (getElem?_of_getD i4 0#32) count vs w (by omega) x

/-- What `Run` leaves behind. -/
structure Ended (T0 : TreeTable) (C : Nat → Option Nat) (K : List Val) (D : Giving) (W0 : Val → Prop) (x : BitVec 32 × Runner) : Prop where
  fixed : Fixed C K D x.2
  tables : Tables T0 K D x.2
  value : ∃ w, Is x.2._trees w x.1 ∧ W0 w

theorem run_ok (fixed : Fixed C K D r) (tables : Tables T0 K D r) {f : BitVec 32} {values : Array (BitVec 32)} {vs : List Val} (args : Listed r._trees values 0 vs) (len : vs.length = values.size) (size : values.size < 2 ^ 31) :
    (r.Run f values).ifReturns (Ended T0 C K D (D f.toNat vs)) := by
  unfold Runner.Run
  refine ite_ok (fun i => ?_) fun _ => trivial
  refine ite_ok (fun e => ?_) fun _ => trivial
  have count : r._counts[f.toNat]? = some (BitVec.ofNat 32 values.size) := by rw [e]; exact getElem?_of_getD i 0#32
  have few := fixed.counts _ _ count
  rw [toNat_ofNat (by omega)] at few
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (begin_ok fixed tables args len count few) fun u start => ?_
  refine loop_ifReturns (fun s => State T0 C K D (D f.toNat vs)
    { _code := s.2.2.1, _starts := s.2.2.2.1, _counts := s.2.2.2.2.1, _remembered := s.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.1,
      _trees := { _cells := s.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.1 },
      _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 },
      _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, _result := s.2.1 }) start ?_
  intro s state
  unfold Runner.Run.loop1
  refine ite_ok (fun ended => ?_) fun going => ?_
  · rcases state.run with ⟨_, w⟩ | ⟨g, n, l, W, h, _⟩
    · exact ⟨state.fixed, state.tables, w⟩
    · have := h.bottom
      dsimp only at this
      rw [ended] at this
      exact absurd this (by decide)
  · simp only [Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (step_ok state going) fun u ok => ok
end Loop
#print axioms Loop.run_ok
