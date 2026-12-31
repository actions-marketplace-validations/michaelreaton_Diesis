-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Checking
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner Acceptance)

/-!
# What stays, and what is stored
-/

namespace Loop
open Machine (Val Code Does Gives program enc)
open ConLeche (Env Declaration NatOpPinSet PureRun)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {C : Nat → Option Nat} {K : List Val} {P : List Code} {m : Mach}

theorem Keeps.refl (right : Right C K P m) : Keeps C K P m m := ⟨right, .refl _, rfl, rfl⟩
theorem Keeps.trans {k l : Mach} (h : Keeps C K P m k) (g : Keeps C K P k l) : Keeps C K P m l := ⟨g.right, h.grows.trans g.grows, g.environment.trans h.environment, g.pins.trans h.pins⟩

/-- An array in .NET has fewer than 2^31 places. -/
theorem requireStored_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) {E : Env} (a : Is m._runner._trees (enc E) m._environment) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (m.RequireStored declarations).ifReturns fun k => Keeps C K P m k ∧ ∀ i < declarations.size, ∃ d : Declaration, Is k._runner._trees (enc d) (declarations.getD i 0#32) ∧ Machine.Stored E d := by
  unfold Compiled.Diesis.Largo.Machine.RequireStored
  refine loop_ifReturns (fun s => s.1.toNat ≤ declarations.size ∧ Keeps C K P m { _runner := { _code := s.2.1, _starts := s.2.2.1, _counts := s.2.2.2.1, _remembered := s.2.2.2.2.1, _constants := s.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _given := { _words := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _environment := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _pins := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _adopted := { _words := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } } ∧
      ∀ i < s.1.toNat, ∃ d : Declaration, Is ({ _runner := { _code := s.2.1, _starts := s.2.2.1, _counts := s.2.2.2.1, _remembered := s.2.2.2.2.1, _constants := s.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _given := { _words := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _environment := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _pins := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _adopted := { _words := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } } : Mach)._runner._trees (enc d) (declarations.getD i 0#32) ∧ Machine.Stored E d)
    ⟨by simp, .refl right, by simp⟩ ?_
  rintro s ⟨le, keeps, before⟩
  unfold Compiled.Diesis.Largo.Machine.RequireStored.loop1
  extract_lets v1
  have vn : (BitVec.ofNat 32 declarations.size).toNat = declarations.size := toNat_ofNat (by omega)
  refine ite_ok (fun lt => ?_) fun ge => ?_
  · obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    refine ite_ok (fun _ => ?_) fun _ => trivial
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (stores_right (m := v1) keeps.right hP (by rw [keeps.environment]; exact keeps.grows.is a) _) ?_
    rintro ⟨stored, k⟩ ⟨more, there⟩
    refine ite_ok (fun yes => ?_) fun _ => trivial
    refine ⟨by show (s.1 + 1#32).toNat ≤ _; omega, keeps.trans more, fun i hi => ?_⟩
    change i < (s.1 + 1#32).toNat at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < s.1.toNat + 1) with hi | rfl
    · exact (before i hi).imp fun _ ⟨x, y⟩ => ⟨more.grows.is x, y⟩
    · exact (there yes).imp fun _ ⟨x, y⟩ => ⟨more.grows.is x, y⟩
  · rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    exact ⟨keeps, fun i hi => before i (by omega)⟩

theorem of_ifReturns {α : Type} {x : Outcome α} {claim : α → Prop} {a : α} (h : x.ifReturns claim) (e : x = .value a) : claim a := by subst e; exact h
end Loop
