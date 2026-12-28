-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Checking
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner Acceptance)

/-!
# Every machine, and what an `Acceptance` says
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
  refine loop_ifReturns (fun s => s.1.toNat ≤ declarations.size ∧ Keeps C K P m { _runner := { _code := s.2.1, _starts := s.2.2.1, _counts := s.2.2.2.1, _remembered := s.2.2.2.2.1, _constants := s.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _given := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _environment := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _pins := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } ∧
      ∀ i < s.1.toNat, ∃ d : Declaration, Is ({ _runner := { _code := s.2.1, _starts := s.2.2.1, _counts := s.2.2.2.1, _remembered := s.2.2.2.2.1, _constants := s.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _given := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _environment := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _pins := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } : Mach)._runner._trees (enc d) (declarations.getD i 0#32) ∧ Machine.Stored E d)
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

/-- What can be done with a machine: a start, and then the public methods that change it, in any order and with any numbers. The others only tell something. -/
inductive Reachable (start : Outcome Mach) : Mach → Prop
  | new {m : Mach} : start = .value m → Reachable start m
  | number {m : Mach} {n i} {k : Mach} : Reachable start m → m.Number n = .value (i, k) → Reachable start k
  | tree {m : Mach} {t bs i} {k : Mach} : Reachable start m → bs.size < 2 ^ 31 → m.Tree t bs = .value (i, k) → Reachable start k
  | tree1 {m : Mach} {t a i} {k : Mach} : Reachable start m → m.Tree1 t a = .value (i, k) → Reachable start k
  | tree2 {m : Mach} {t a b i} {k : Mach} : Reachable start m → m.Tree2 t a b = .value (i, k) → Reachable start k
  | forget {m k : Mach} : Reachable start m → m.Forget = .value k → Reachable start k
  | usePins {m : Mach} {a} {k : Mach} : Reachable start m → m.UsePins a = .value k → Reachable start k
  | declare {m : Mach} {a i} {k : Mach} : Reachable start m → m.Declare a = .value (i, k) → Reachable start k
  | stores {m : Mach} {a i} {k : Mach} : Reachable start m → m.Stores a = .value (i, k) → Reachable start k
  | acceptance {m : Mach} {ds a} {k : Mach} : Reachable start m → ds.size < 2 ^ 31 → Compiled.Diesis.Largo.Acceptance.Of m ds = .value (a, k) → Reachable start k

theorem of_ifReturns {α : Type} {x : Outcome α} {claim : α → Prop} {a : α} (h : x.ifReturns claim) (e : x = .value a) : claim a := by subst e; exact h

theorem Reachable.right {start : Outcome Mach} (hP : (fun i => P[i]?) = program) (begins : start.ifReturns fun m => Right C K P m ∧ Accepted m) {m : Mach} (h : Reachable start m) : Right C K P m ∧ Accepted m := by
  have step {m k : Mach} {i : BitVec 32} {x : Outcome (BitVec 32 × Mach)} (a : Right C K P m ∧ Accepted m) (h : x.ifReturns fun y => Keeps C K P m y.2) (e : x = .value (i, k)) : Right C K P k ∧ Accepted k :=
    have r := of_ifReturns h e; ⟨r.right, a.2.keep r⟩
  induction h with
  | new e => exact of_ifReturns (claim := fun m => Right C K P m ∧ Accepted m) begins e
  | number _ e ih => exact step ih (number_keeps ih.1 _) e
  | tree _ few e ih => exact step ih (tree_keeps ih.1 _ _ few) e
  | tree1 _ e ih => exact step ih (tree1_keeps ih.1 _ _) e
  | tree2 _ e ih => exact step ih (tree2_keeps ih.1 _ _ _) e
  | forget _ e ih => have r := of_ifReturns (forget_keeps ih.1) e; exact ⟨r.right, ih.2.keep r⟩
  | usePins _ e ih => exact of_ifReturns (claim := fun m => Right C K P m ∧ Accepted m) (usePins_right ih.1 hP ih.2 _) e
  | declare _ e ih => exact of_ifReturns (claim := fun x => Right C K P x.2 ∧ Accepted x.2) (declare_right ih.1 hP ih.2 _) e
  | stores _ e ih => obtain ⟨E, _, _, a, _⟩ := ih.2; have r := (of_ifReturns (stores_right ih.1 hP a _) e).1; exact ⟨r.right, ih.2.keep r⟩
  | @acceptance m ds a k _ few e ih =>
    obtain ⟨E, _, _, there, _⟩ := ih.2
    have r : (Compiled.Diesis.Largo.Acceptance.Of m ds).ifReturns fun x => Keeps C K P m x.2 := by
      simp only [Compiled.Diesis.Largo.Acceptance.Of, Outcome.bind_ifReturns]
      exact Outcome.ifReturns_mono (requireStored_right ih.1 hP there ds few) fun k h => h.1
    have r := of_ifReturns r e; exact ⟨r.right, ih.2.keep r⟩
end Loop
