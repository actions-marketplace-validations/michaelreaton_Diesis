-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Reduce
import Allegro.Calculate
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules for natural numbers. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}
variable (wf : EnvWF env) (g : Good nm D env m)

/-- .NET's sum of two numbers, if it gives one. -/
theorem sum_is (a b : BigInteger) : (a.add b).ifReturns fun v => v.value = a.value + b.value := by
  unfold BigInteger.add BigInteger.checked; split <;> simp

include g

theorem valueOf_is (t : W) : (m.ValueOf (node m t)).ifReturns fun v => 0 ≤ v.value ∧ (kind (node m t) = 9#32 → v.value.toNat = (table m).value t) ∧ (kind (node m t) ≠ 9#32 → v.value = 0) := by
  have zero : (BigInteger.of 0).value = 0 := by decide
  unfold Compiled.Diesis.Rules.Rules.ValueOf
  run g
  split
  · rename_i k
    have val : (table m).value t = valueOf (big m) (node m t) := rfl
    rw [val]; unfold valueOf; rw [ite_eq_left k]
    rcases g.numbers t k with ⟨z, l⟩ | ⟨z, l, p⟩
    · rw [ite_eq_left z, ite_eq_left z]
      have e : (BigInteger.ofInt64 ((node m t).First.signExtend 64)).value = ((node m t).First.toNat : Int) := by
        rw [BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega)]
      simp only [Outcome.value_ifReturns, e]
      exact ⟨by omega, fun _ => by omega, fun h => absurd k h⟩
    · rw [ite_eq_right z, ite_eq_right z, ite_eq_left (by simpa [BitVec.ult] using l), ite_eq_left (by have := g.roomNumbers; omega)]
      rw [show m._numbers.getD (node m t).First.toNat (BigInteger.of 0) = big m (node m t).First from by unfold big; rw [ite_eq_left (by simpa [BitVec.ult] using l)]]
      exact ⟨p, fun _ => rfl, fun h => absurd k h⟩
  · rename_i k; exact ⟨by rw [zero]; decide, fun h => absurd h k, fun _ => zero⟩

omit g in
theorem noLevels {t : W} (k : kind (node m t) = 21#32) : Lvs (table m) nm t [] := .nil k

theorem isConstant_is (t n : W) : (m.IsConstant t n).ifReturns fun b => b = true → n ≠ 0#32 ∧ Ex (table m) nm t (.const (nm n) []) := by
  unfold Compiled.Diesis.Rules.Rules.IsConstant
  run g
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨k, rfl, z⟩ := h
    simp only [Outcome.value_ifReturns, decide_eq_true_eq]
    exact fun l => ⟨z, .const k (noLevels l)⟩
  · exact nofun

/-- A number, or the constructor for zero, is what con-leche reads as a number. -/
theorem isNumber_is (t : W) : (m.IsNumber_Diesis_Rules_Node (node m t)).ifReturns fun b => b = true → t ≠ 0#32 ∧ ∀ e, Ex (table m) nm t e → ∃ n, rawNatLit? e = some n ∧ (m.ValueOf (node m t)).ifReturns fun v => 0 ≤ v.value ∧ v.value.toNat = n := by
  have v := valueOf_is g t
  unfold Compiled.Diesis.Rules.Rules.IsNumber_Diesis_Rules_Node
  run g
  split
  · rename_i k
    refine fun _ => ⟨fun h => by rw [h, g.first] at k; exact absurd k (by decide), fun e x => ?_⟩
    rw [x.one (.nat k)]
    exact ⟨_, rfl, Outcome.ifReturns_mono v fun _ h => ⟨h.1, h.2.1 k⟩⟩
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨k, l, z⟩ := h
    simp only [Outcome.value_ifReturns, decide_eq_true_eq]
    refine fun n => ⟨fun h => by rw [h, g.first] at k; exact absurd k (by decide), fun e x => ?_⟩
    rw [x.one (.const k (noLevels n)), table_node, l, (g.names.zero z).1]
    exact ⟨0, by simp [rawNatLit?], Outcome.ifReturns_mono v fun _ h => ⟨h.1, by rw [h.2.2 (by rw [k]; decide)]; rfl⟩⟩
  · exact nofun

/-- A calculation is one of con-leche's, applied to two arguments. -/
theorem operation_is (t : W) : (m.Operation t).ifReturns fun o => o ≠ 0#32 → ∃ n a b, operationName o = some n ∧ Ex (table m) nm t (.app (.app (.const n []) a) b) ∧
    Ex (table m) nm (node m (node m t).First).Second a ∧ Ex (table m) nm (node m t).Second b := by
  unfold Compiled.Diesis.Rules.Rules.Operation
  run g
  split
  case isFalse => exact fun h => absurd rfl h
  rename_i k
  try simp only [Outcome.value_bind]
  split
  case isFalse => exact fun h => absurd rfl h
  rename_i k'
  split
  case isFalse => exact fun h => absurd rfl h
  rename_i c
  split
  case isFalse => exact fun h => absurd rfl h
  rename_i l
  intro o
  obtain ⟨n, p, q⟩ := g.names.operation _ o
  obtain ⟨_, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | app _ x y =>
    cases x with
    | app _ z x =>
      cases z.one (.const c (noLevels l))
      exact ⟨n, _, _, p, q ▸ .app k (.app k' (.const c (noLevels l)) x) y, x, y⟩
    | _ => simp_all
  | _ => simp_all

omit g in
/-- An operation of con-leche, as a step. -/
theorem operates {o : W} {n : Name} (h : operationName o = some n) : n ∈ natBinOpNames := by
  unfold operationName at h
  split at h
  all_goals first | (obtain rfl := Option.some.inj h; decide) | cases h

omit g in
theorem compares {o : W} {n : Name} (h : operationName o = some n) (c : o = 5#32 ∨ o = 6#32) (a b : Nat) :
    natOpResult n a b = some (.const (if (if o = 5#32 then a = b else a ≤ b) then boolTrueName else boolFalseName) []) := by
  rcases c with rfl | rfl <;> (cases h; simp (decide := true) only [natOpResult, ite_true, ite_false])

omit g in
theorem calculates {o : W} {n : Name} (h : operationName o = some n) {v a b : Nat} (r : Right o v a b) : natOpResult n a b = some (.lit (.natVal v)) := by
  unfold operationName at h
  split at h
  all_goals first | (obtain rfl := Option.some.inj h) | (cases h; done)
  all_goals first | exact r.elim | (change v = _ at r; subst r; rfl) | (change v = _ at r; subst r; simp (decide := true) only [natOpResult, ite_true, ite_false])

include wf

theorem numberOpens_kept (before s t : W) : Keeps nm D env m (m.NumberOpens before s t) := by
  unfold Compiled.Diesis.Rules.Rules.NumberOpens
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  have one : (BigInteger.of 1).value = 1 := by decide
  have zero : (BigInteger.of 0).value = 0 := by decide
  refine bound (valueOf_is g _) fun v hv => ?_
  have hv := hv.2.1 k
  split
  · rename_i z
    simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
    refine bound (isConstant_is g _ _) fun b hb => ?_
    cases b
    · exact Kept.refl g
    obtain ⟨nz, x⟩ := hb rfl
    refine step wf g _ _ _ ⟨_, _, .nat k, x, fun d _ => ?_⟩
    rw [← hv, z, (g.names.zero nz).1]
    exact .natLit (g.names.zero nz).2
  rename_i z
  split
  case isFalse => exact Kept.refl g
  rename_i a
  refine bound (isConstant_is g _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨nz, x⟩ := hb rfl
  rw [ite_eq_left rfl]
  split
  case isFalse => exact Kept.refl g
  rename_i l
  refine bound (valueOf_is g _) fun w hw => ?_
  refine bound (sum_is _ _) fun s hs => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [BigInteger.eq, decide_eq_true_eq] at e
  refine step wf g _ _ _ ⟨_, _, .nat k, .app a x (.nat l), fun d _ => ?_⟩
  rw [← hv, table_node, ← hw.2.1 l, show v.value.toNat = w.value.toNat + 1 by have := hw.1; omega, (g.names.successor nz).1]
  exact .natLit (g.names.successor nz).2

theorem successor_kept (before s f t : W) : Keeps nm D env m (m.Successor before s f t) := by
  unfold Compiled.Diesis.Rules.Rules.Successor
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i a
  have one : (BigInteger.of 1).value = 1 := by decide
  refine bound (isConstant_is g _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨nz, x⟩ := hb rfl
  rw [ite_eq_left rfl]
  refine bound (reduced_is g _ _) fun r hr => ?_
  refine bound (isNumber_is g _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  split
  case isFalse => exact Kept.refl g
  rename_i l
  refine bound (valueOf_is g _) fun v hv => ?_
  obtain ⟨_, y, _⟩ := g.isTerm (t := s) (by rw [a]; decide)
  cases y with
  | app _ y y' =>
    cases y.one x
    obtain ⟨w, p, q⟩ := hr _ y' (hb rfl).1
    obtain ⟨n, i, j⟩ := (hb rfl).2 _ p
    refine bound j fun u hu => ?_
    refine bound (sum_is _ _) fun s hs => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i e
    simp only [BigInteger.eq, decide_eq_true_eq] at e
    refine step wf g _ _ _ ⟨_, _, .app a x y', .nat l, fun d s => ?_⟩
    rw [← hv.2.1 l, show v.value.toNat = n + 1 by have := hu.1; omega, (g.names.successor nz).1]
    exact .natSucc (g.names.successor nz).2 (q d s.2) i
  | _ => simp_all

theorem compare_kept (before s f h t : W) : Keeps nm D env m (m.Compare before s f h t) := by
  unfold Compiled.Diesis.Rules.Rules.Compare
  run g
  refine bound (operation_is g _) fun o ho => ?_
  try run g
  refine bound (reduced_is g _ _) fun r hr => ?_
  try run g
  refine bound (reduced_is g _ _) fun r' hr' => ?_
  try run g
  split
  case isFalse => exact Kept.refl g
  rename_i c
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨n, a, b, no, x, xa, xb⟩ := ho (by rintro rfl; revert c; decide)
  refine bound (isNumber_is g _) fun i hi => ?_
  cases i
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  refine bound (isNumber_is g _) fun i hi' => ?_
  cases i
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  obtain ⟨wa, pa, qa⟩ := hr _ xa (hi rfl).1
  obtain ⟨wb, pb, qb⟩ := hr' _ xb (hi' rfl).1
  obtain ⟨na, ra, va⟩ := (hi rfl).2 _ pa
  obtain ⟨nb, rb, vb⟩ := (hi' rfl).2 _ pb
  refine bound va fun u hu => ?_
  refine bound vb fun u' hu' => ?_
  refine bound (isConstant_is g _ _) fun i hi => ?_
  cases i
  · exact Kept.refl g
  obtain ⟨nz, y⟩ := hi rfl
  refine step wf g _ _ _ ⟨_, _, x, y, fun d w => ?_⟩
  refine .natOp (operates no) (qa d w.1.2) ra (qb d w.2) rb ?_
  rw [compares no c]
  have e : (if o = 5#32 then u.eq u' else !(u'.lt u)) = decide (if o = 5#32 then na = nb else na ≤ nb) := by
    have := hu.1; have := hu'.1
    split
    · simp only [BigInteger.eq, decide_eq_decide]; omega
    · simp only [BigInteger.lt, ← decide_not, decide_eq_decide]; omega
  simp only [decide_eq_true_eq] at *
  rw [e] at *
  by_cases q : (if o = 5#32 then na = nb else na ≤ nb)
  · simp only [q, decide_true, ite_true] at nz ⊢; rw [g.names.isTrue nz]
  · simp only [q, decide_false, ite_false, Bool.false_eq_true] at nz ⊢; rw [g.names.isFalse nz]

theorem calculate_kept (before s f h : W) : Keeps nm D env m (m.Calculate before s f h) := by
  unfold Compiled.Diesis.Rules.Rules.Calculate
  run g
  refine bound (operation_is g _) fun o ho => ?_
  try run g
  refine bound (reduced_is g _ _) fun r hr => ?_
  try run g
  refine bound (reduced_is g _ _) fun r' hr' => ?_
  try run g
  split
  · exact Kept.refl g
  rename_i c
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
  obtain ⟨n, a, b, no, x, xa, xb⟩ := ho c.1
  refine bound (isNumber_is g _) fun i hi => ?_
  cases i
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  refine bound (isNumber_is g _) fun i hi' => ?_
  cases i
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  obtain ⟨wa, pa, qa⟩ := hr _ xa (hi rfl).1
  obtain ⟨wb, pb, qb⟩ := hr' _ xb (hi' rfl).1
  obtain ⟨na, ra, va⟩ := (hi rfl).2 _ pa
  obtain ⟨nb, rb, vb⟩ := (hi' rfl).2 _ pb
  have next : Keeps nm D env m ((m.ValueOf (node m r)).bind fun r10 => (m.ValueOf (node m r')).bind fun r11 => (Compiled.Diesis.Rules.Rules.Result o r10 r11).bind fun r12 =>
      (m.AddNumber r12).bind fun r13 => if r13.1 = 0#32 then .value (0#32, r13.2) else r13.2.Step before s r13.1) := by
    refine bound va fun u hu => ?_
    refine bound vb fun u' hu' => ?_
    refine bound (result_is o u u' hu.1 hu'.1) fun v hv => ?_
    refine bound (addNumber_is g v) fun z hz => ?_
    split
    · exact hz.1
    rename_i nz
    obtain ⟨pos, y⟩ := hz.2 nz
    refine Outcome.ifReturns_mono (step wf hz.1.good before s z.1 ⟨_, _, x.grow hz.1.terms, y, fun d w => ?_⟩) fun _ h => hz.1.trans h
    refine .natOp (operates no) (qa d w.1.2) ra (qb d w.2) rb (calculates no ?_)
    have := hv pos
    rwa [hu.2, hu'.2] at this
  split
  · exact next
  try run g
  split
  case isFalse => exact Kept.refl g
  split
  · exact next
  · exact Kept.refl g

omit wf in
theorem sameNumber_kept (f t : W) : Keeps nm D env m (m.SameNumber f t) := by
  unfold Compiled.Diesis.Rules.Rules.SameNumber
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i a
  split
  case isFalse => exact Kept.refl g
  rename_i b
  refine bound (valueOf_is g _) fun v hv => ?_
  refine bound (valueOf_is g _) fun w hw => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [BigInteger.eq, decide_eq_true_eq] at e
  obtain ⟨_, _, p, q, r⟩ := g.ofReduces k
  refine say g _ _ _ _ fun _ => .reduces (by rw [says_of]; decide) p (.nat b) ?_
  rw [← hw.2.1 b, ← e, hv.2.1 a, ← q.one (.nat a)]
  exact r
end Allegro
