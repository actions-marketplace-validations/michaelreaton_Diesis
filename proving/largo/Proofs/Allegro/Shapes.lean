-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Knowing
import Allegro.Spines
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What the environment says of recursors, constructors and structures becomes facts. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit ask after)
variable {E : Env} {j : M} {nm : W → Name} {m : M} {T : Table}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Numbers -/

theorem small_of {x n : W} (hn : n.toNat < 2 ^ 31) (neg : x.slt 0#32 = false) (few : x.slt n = true) : x.toNat < n.toNat := by
  have := range32 x; have := range32 n
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toInt_zero] at neg few; omega

theorem and_part (a b c : W) (h : a &&& 15#32 = b) (k : 15#32 &&& c = c) : a &&& c = b &&& c := by
  rw [← h, BitVec.and_assoc, k]

/-- The number of a fact about a rule: four marks and then the number of fields. -/
theorem marks_parts (marks fields : W) (hm : marks.toNat < 16) (hf : fields.toNat < 2 ^ 20) :
    (marks ||| fields <<< 4#32).toNat < 2 ^ 26 ∧ (marks ||| fields <<< 4#32).sshiftRight' 4#32 = fields ∧ (marks ||| fields <<< 4#32) &&& 15#32 = marks := by
  have shift : (fields <<< 4#32).toNat = fields.toNat <<< 4 := by
    show (fields <<< (4 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
  have e : (marks ||| fields <<< 4#32).toNat = fields.toNat * 16 + marks.toNat := by
    rw [BitVec.toNat_or, shift, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show marks.toNat < 2 ^ 4 from hm), Nat.shiftLeft_eq]
  refine ⟨by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    show ((marks ||| fields <<< 4#32).sshiftRight 4).toNat = _
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, e]; omega), BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem mark_parts (mark fields : W) (hm : mark.toNat < 2) (hf : fields.toNat < 2 ^ 20) :
    (mark ||| fields <<< 1#32).toNat < 2 ^ 26 ∧ (mark ||| fields <<< 1#32).sshiftRight' 1#32 = fields ∧ (mark ||| fields <<< 1#32) &&& 1#32 = mark := by
  have shift : (fields <<< 1#32).toNat = fields.toNat <<< 1 := by
    show (fields <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
  have e : (mark ||| fields <<< 1#32).toNat = fields.toNat * 2 + mark.toNat := by
    rw [BitVec.toNat_or, shift, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show mark.toNat < 2 ^ 1 from hm), Nat.shiftLeft_eq]
  refine ⟨by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    show ((mark ||| fields <<< 1#32).sshiftRight 1).toNat = _
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, e]; omega), BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem shifted (a b f : W) (k : Nat) (hk : k + 5 < 32) : (a ||| b <<< 5#32) ||| f <<< (BitVec.ofNat 32 (k + 5)) = a ||| ((b ||| f <<< (BitVec.ofNat 32 k)) <<< 5#32) := by
  have e : f <<< (BitVec.ofNat 32 (k + 5)) = (f <<< (BitVec.ofNat 32 k)) <<< 5#32 := by
    show f <<< (BitVec.ofNat 32 (k + 5)).toNat = (f <<< (BitVec.ofNat 32 k).toNat) <<< (5#32).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (5#32).toNat = 5 from rfl, BitVec.shiftLeft_add]
  rw [e, BitVec.or_assoc]
  congr 1
  show b <<< (5 : Nat) ||| (f <<< (BitVec.ofNat 32 k)) <<< (5 : Nat) = (b ||| f <<< (BitVec.ofNat 32 k)) <<< (5 : Nat)
  rw [BitVec.shiftLeft_or_distrib]

/-! ### What stands under binders -/

theorem Below.peeled {n : Nat} {t r : W} (h : Below T 7#32 n t r) : ∀ {e : Expr}, Ex T nm t e → (peelPis n e).isSome = true := by
  induction h with
  | zero => intro e _; rfl
  | succ k _ ih =>
    intro e x
    cases x with
    | pi _ _ x => exact ih x
    | _ => simp_all

theorem Below.body {n : Nat} {t r : W} (h : Below T 6#32 n t r) : ∀ {e : Expr}, Ex T nm t e → Ex T nm r (e.lamBody n) := by
  induction h with
  | zero => intro e x; cases e <;> exact x
  | succ k _ ih =>
    intro e x
    cases x with
    | lam _ _ x => exact ih x
    | _ => simp_all

/-! ### What stands in a constant -/

theorem Joined.entry (h : Joined E j) {c : W} (k : (constant j c).Kind ≠ 0#32) : ∃ ci, At (V j) (constant j c).All (enc ci) ∧ ∀ nm, Agrees j nm → E.find? (nm c) = some ci := by
  obtain ⟨nm0, a0⟩ := h.names
  obtain ⟨ci, _, there⟩ := (h.shapes nm0 a0 c k).all
  refine ⟨ci, there, fun nm a => ?_⟩
  obtain ⟨ci', found, there'⟩ := (h.shapes nm a c k).all
  rw [found, Machine.enc_inj.mp (there'.same there)]

theorem Joined.tables (h : Joined E j) {c : W} (k : (constant j c).Kind ≠ 0#32) (s : (constant j c).Projections.slt 0#32 = false) : ∃ tbl, At (V j) (constant j c).Projections (enc tbl) ∧ ∀ nm, Agrees j nm → E.findTable? (nm c) = some tbl := by
  obtain ⟨nm0, a0⟩ := h.names
  obtain ⟨tbl, _, there⟩ := (h.shapes nm0 a0 c k).projections s
  refine ⟨tbl, there, fun nm a => ?_⟩
  obtain ⟨tbl', found, there'⟩ := (h.shapes nm a c k).projections s
  rw [found, Machine.enc_inj.mp (there'.same there)]

theorem tag_family {c : ConstantInfo} {vs : List Machine.Val} (h : enc c = .con 3 vs) : ∃ cv caps, c = .indInfo cv caps := by
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | _ => injection h with q _; simp at q
theorem tag_constructor {c : ConstantInfo} {vs : List Machine.Val} (h : enc c = .con 4 vs) : ∃ cv nP nF F, c = .ctorInfo cv nP nF F := by
  cases c with
  | ctorInfo cv nP nF F => exact ⟨cv, nP, nF, F, rfl⟩
  | _ => injection h with q _; simp at q
theorem tag_recursor {c : ConstantInfo} {vs : List Machine.Val} (h : enc c = .con 5 vs) : ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
  cases c with
  | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
  | _ => injection h with q _; simp at q

theorem branchAt (h : Joined E j) {i : W} {v : Machine.Val} (a : At (V j) i v) (k : Nat) (few : k < 8) (there : k < v.args.length) : (j._largo.Branch i (BitVec.ofNat 32 k)).ifReturns fun r => At (V j) r (v.part k) := by
  have e : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have := Machine.branch_is h.largo a (place := BitVec.ofNat 32 k) (by rw [e]; exact there)
  rwa [e] at this

/-- A number that the caller gives stands at this value. -/
theorem numberAt (h : Joined E j) {q x : W} {n : Nat} (a : At (V j) q (enc n)) : (j._largo.IsNumber_int_System_Numerics_BigInteger q (BigInteger.ofInt64 (x.signExtend 64))).ifReturns fun r => r = true → n = x.toNat :=
  Outcome.ifReturns_mono (Machine.isNumber_is a _) fun _ ok yes => by
    obtain ⟨k, e, a'⟩ := ok yes
    have : enc n = Machine.Val.num k := a.same a'
    injection this with this
    exact this.trans (number_nat e)

/-- A name that the caller gives stands at this value. -/
theorem nameAt (h : Joined E j) {q x : W} {n : Name} (a : At (V j) q (enc n)) : (j.IsName q x).ifReturns fun r => r = true → ∀ nm, Agrees j nm → nm x = n :=
  Outcome.ifReturns_mono (isName_is h _ _) fun _ ok yes nm ag => (Machine.enc_inj.mp (a.same (ok yes nm ag))).symm

theorem recursorIs_joined (h : Joined E j) (name major leading : W) : (j.RecursorIs name major leading).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.RecursorIs
  refine reading (g0.constant _) ?_
  extract_lets v1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_false] at k
  obtain ⟨known, neg, few, neg', few'⟩ := k
  have small : major.toNat < 2 ^ 24 := small_of (by decide) neg few
  have small' : leading.toNat < 2 ^ 24 := small_of (by decide) neg' few'
  obtain ⟨ci, all, found⟩ := h.entry known
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := tag_recursor et
  refine after (branchAt h all 1 (by decide) (by inside)) fun q hq => ?_
  refine after (numberAt h (n := mI) hq) fun b hb => ?_
  refine ask (fun e1 => ?_) fun _ => h
  refine after (branchAt h all 2 (by decide) (by inside)) fun q' hq' => ?_
  refine after (numberAt h (n := rP) hq') fun b hb' => ?_
  refine ask (fun e2 => ?_) fun _ => h
  have up : (major + 1#32).toNat = major.toNat + 1 := next_count (by omega)
  refine after (under_is g0 _ _ _ (by rw [up]; omega)) fun r hr => ?_
  refine ask (fun _ => h) fun nz => ?_
  refine h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => .recursor (by rw [says_of]; decide) small small' ?_
  obtain ⟨ci, ty, found', _, rfl, x⟩ := (h.good nm a).constants.type _ known
  cases (found nm a).symm.trans found'
  cases hb e1; cases hb' e2
  have below := hr.resolve_left nz
  rw [up] at below
  exact ⟨cv, isK, rules, found nm a, below.peeled x⟩

theorem constructorIs_joined (h : Joined E j) (name parameters fields family : W) : (j.ConstructorIs name parameters fields family).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.ConstructorIs
  refine reading (g0.constant _) ?_
  refine reading (g0.constant _) ?_
  extract_lets v1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_false] at k
  obtain ⟨known, known', neg, few, neg', few'⟩ := k
  have small : parameters.toNat < 2 ^ 24 := small_of (by decide) neg few
  have small' : fields.toNat < 2 ^ 20 := small_of (by decide) neg' few'
  obtain ⟨ci, all, found⟩ := h.entry known
  obtain ⟨ci', all', found'⟩ := h.entry known'
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cv, nP, nF, F, rfl⟩ := tag_constructor et
  refine after (Machine.tag_is h.largo all') fun t' ⟨vs', et'⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cvT, caps, rfl⟩ := tag_family et'
  refine after (branchAt h all 3 (by decide) (by inside)) fun q hq => ?_
  refine after (nameAt h (n := F) hq) fun b hb => ?_
  refine ask (fun e1 => ?_) fun _ => h
  refine after (branchAt h all 1 (by decide) (by inside)) fun q hq => ?_
  refine after (numberAt h (n := nP) hq) fun b hb' => ?_
  refine ask (fun e2 => ?_) fun _ => h
  refine after (branchAt h all 2 (by decide) (by inside)) fun q hq => ?_
  refine after (numberAt h (n := nF) hq) fun b hb'' => ?_
  refine ask (fun e3 => ?_) fun _ => h
  have up : (parameters + fields).toNat = parameters.toNat + fields.toNat := by bv_omega
  refine after (under_is g0 _ _ _ (by rw [up]; omega)) fun r hr => ?_
  refine ask (fun _ => h) fun nz => ?_
  obtain ⟨p1, p2⟩ := fact_parts 20#32 fields (by decide) (.inl (by omega))
  refine h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => .constructor (by rw [says_of]; exact p1) small (by rw [number_of, p2]; exact small') ?_
  obtain ⟨ci, ty, found2, _, rfl, x⟩ := (h.good nm a).constants.type _ known
  cases (found nm a).symm.trans found2
  cases hb' e2; cases hb'' e3
  have below := hr.resolve_left nz
  rw [up] at below
  rw [number_of, p2]
  have fam := hb e1 nm a
  subst fam
  exact ⟨cv, cvT, caps, found nm a, below.peeled x, found' nm a⟩
end Allegro
