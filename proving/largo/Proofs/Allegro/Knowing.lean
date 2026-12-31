-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Learning
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The methods that make the rules know a constant or a special name, and those that keep and drop terms. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant Rules)
open Machine (At enc limit nameNumber ask after)
variable {E E' : Env} {j : M} {nm : W → Name} {m : M}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem returns_always {α : Type} {x : Outcome α} {p : Prop} (h : p) : x.ifReturns fun _ => p := by cases x <;> trivial

/-- The list of constants that nobody has looked at begins with a constant of the environment. -/
theorem requireUnread_is (h : Joined E j) : j.RequireUnread.ifReturns fun _ => ∃ (c : ConstantInfo) (cs : List ConstantInfo), At (V j) j._unread (enc (c :: cs)) ∧ (c :: cs) <:+ E.consts := by
  unfold Compiled.Diesis.Rules.Rules.RequireUnread
  refine ask (fun _ => trivial) (fun no => ?_)
  rcases h.unread with neg | ⟨cs, a, suffix⟩
  · exact absurd neg no
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun _ => trivial) (fun z => ?_)
  cases cs with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons c cs => exact ⟨c, cs, a, suffix⟩

/-- Every constant has its name, its level parameters and its type in the first place. -/
theorem constant_args (c : ConstantInfo) : 0 < (enc c).args.length := by cases c <;> inside
theorem part_constant (c : ConstantInfo) : (enc c).part 0 = enc c.toConstantVal := by cases c <;> rfl
theorem part_name (v : ConstantVal) : (enc v).part 0 = enc v.name := rfl
theorem part_parameters (v : ConstantVal) : (enc v).part 1 = enc v.levelParams := rfl
theorem part_type (v : ConstantVal) : (enc v).part 2 = enc v.type := rfl
theorem tag_definition (c : ConstantInfo) {vs : List Machine.Val} (h : enc c = .con 1 vs) : ∃ cv v w, c = .defnInfo cv v w ∧ (enc c).part 1 = enc v := by
  cases c with
  | defnInfo cv v w => exact ⟨cv, v, w, rfl, rfl⟩
  | _ => injection h with q _; simp at q

/-- The others after the first one. -/
theorem unread_others (h : Joined E j) {c : ConstantInfo} {cs : List ConstantInfo} (a : At (V j) j._unread (enc (c :: cs))) (suffix : (c :: cs) <:+ E.consts) :
    (j._largo.Branch j._unread 1#32).ifReturns fun r => ∃ cs : List ConstantInfo, At (V j) r (enc cs) ∧ cs <:+ E.consts :=
  Outcome.ifReturns_mono (branch1 h a (show 1 < 2 by decide)) fun _ b => ⟨cs, b, (List.suffix_cons c cs).trans suffix⟩

/-- Another place in the list of constants. -/
theorem Joined.withUnread (h : Joined E j) {u : W} (ok : ∃ cs : List ConstantInfo, At (V j) u (enc cs) ∧ cs <:+ E.consts) : Joined E { j with _unread := u } :=
  ⟨h.largo, h.environment, h.run, h.someNames, h.roomNames, h.sizeNames, h.named, h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, .inr ok,
    fun nm a => (h.good nm a).sameCore rfl, fun nm a => (h.goodReleased nm a).sameCore rfl, h.pairs, h.shapes⟩

theorem skip_joined (h : Joined E j) : j.Skip.ifReturns fun r => Joined E r := by
  unfold Compiled.Diesis.Rules.Rules.Skip
  refine after (requireUnread_is h) fun _ ⟨_, _, a, suffix⟩ => ?_
  exact after (unread_others h a suffix) fun _ ok => h.withUnread ok

/-! ### Names that have a number -/

theorem either {c : Prop} [Decidable c] {a b r : Nat} (h : (if c then a else b) = r) : c ∧ a = r ∨ b = r := by split at h <;> simp_all
theorem in_list {n : Name} {r : Nat} : ∀ {l : List (Name × Nat)} {z : Nat}, l.foldr (fun p b => if n = p.1 then p.2 else b) z = r → (n, r) ∈ l ∨ z = r := by
  intro l z h
  induction l with
  | nil => exact .inr h
  | cons p l ih =>
    rcases either h with ⟨a, b⟩ | b
    · left; rw [a, ← b]; exact List.mem_cons_self
    · exact (ih b).imp (List.mem_cons_of_mem _) id
def operations : List (Name × Nat) := [(natAddName, 1), (natSubName, 2), (natMulName, 3), (natPowName, 4), (natBeqName, 5), (natBleName, 6), (natDivName, 7), (natModName, 8), (natGcdName, 9), (natLandName, 10), (natLorName, 11), (natXorName, 12), (natShiftLeftName, 13), (natShiftRightName, 14)]
def others (E : Env) (n : Name) : Nat :=
  if n = natName then (if natLitStored E then 15 else 0) else if n = natZeroName then (if natLitStored E then 16 else 0) else if n = natSuccName then (if natLitStored E then 17 else 0)
  else if n = boolTrueName then 18 else if n = boolFalseName then 19 else if n = stringName then (if strGateOk E then 20 else 0) else 0
theorem nameNumber_list (E : Env) (n : Name) : nameNumber E n = operations.foldr (fun p b => if n = p.1 then p.2 else b) (others E n) := by
  unfold nameNumber others
  simp only [operations, List.foldr_cons, List.foldr_nil]
theorem others_are (E : Env) (n : Name) : others E n = 0 ∨ others E n = 15 ∧ n = natName ∧ natLitStored E = true ∨ others E n = 16 ∧ n = natZeroName ∧ natLitStored E = true ∨ others E n = 17 ∧ n = natSuccName ∧ natLitStored E = true ∨
    others E n = 18 ∧ n = boolTrueName ∨ others E n = 19 ∧ n = boolFalseName ∨ others E n = 20 ∧ n = stringName ∧ strLitStored E = true ∧ strTableOk E = true := by
  have gate : strGateOk E = true → strLitStored E = true ∧ strTableOk E = true := fun h => by
    simp only [strGateOk, Bool.and_eq_true] at h; exact ⟨h.2, h.1⟩
  unfold others
  split
  · split <;> simp_all
  split
  · split <;> simp_all
  split
  · split <;> simp_all
  split
  · simp_all
  split
  · simp_all
  split
  · split
    · rename_i q; have := gate q; simp_all
    · simp
  · simp
theorem operation_all : ∀ p ∈ operations, 1 ≤ p.2 ∧ p.2 ≤ 14 ∧ operationName (BitVec.ofNat 32 p.2) = some p.1 := by
  simp only [operations, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> exact ⟨by decide, by decide, rfl⟩

/-- What the numbers from 1 to 14 say of a name. -/
theorem operation_name {E : Env} {n : Name} {k : W} (h : k.toNat = nameNumber E n) (some : k ≠ 0#32) (few : ¬(14#32).slt k = true) : operationName k = Option.some n := by
  have pos := Nat.pos_of_ne_zero (not_zero some)
  rw [nameNumber_list] at h
  have r1 := range32 k
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (14#32).toInt = 14 from rfl] at few
  rcases in_list h.symm with there | other
  · have := (operation_all _ there).2.2
    simpa using this
  · rcases others_are E n with q | ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩ <;> omega

/-- What the numbers above 14 say of a name. -/
theorem special_name {E : Env} {n : Name} {k : W} (h : k.toNat = nameNumber E n) (high : 14 < k.toNat) : k = 15#32 ∧ n = natName ∧ natLitStored E = true ∨ k = 16#32 ∧ n = natZeroName ∧ natLitStored E = true ∨
    k = 17#32 ∧ n = natSuccName ∧ natLitStored E = true ∨ k = 18#32 ∧ n = boolTrueName ∨ k = 19#32 ∧ n = boolFalseName ∨ k = 20#32 ∧ n = stringName ∧ strLitStored E = true ∧ strTableOk E = true := by
  rw [nameNumber_list] at h
  have to : ∀ i : Nat, k.toNat = i → k = BitVec.ofNat 32 i := fun i e => by rw [← e]; simp
  rcases in_list h.symm with there | other
  · have := (operation_all _ there).2.1; simp only at this; omega
  · rcases others_are E n with q | ⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩
    · omega
    · exact .inl ⟨to _ (by omega), r⟩
    · exact .inr (.inl ⟨to _ (by omega), r⟩)
    · exact .inr (.inr (.inl ⟨to _ (by omega), r⟩))
    · exact .inr (.inr (.inr (.inl ⟨to _ (by omega), r⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨to _ (by omega), r⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨to _ (by omega), r⟩))))

/-! ### Constants -/

/-- A pair for a term says what the value says: here it helps to know that it is no level. -/
theorem thing_term {T : Table} {N : Compiled.Diesis.Largo.TreeTable} {t v : W} {x : Thing} {e : Expr} (i : Is T nm t x) (is : 1 ≤ (kind (T.node t)).toNat ∧ (kind (T.node t)).toNat ≤ 11) (a : At N v (encThing x)) (b : At N v (enc e)) : Ex T nm t e := by
  cases x with
  | term e' => cases Machine.enc_inj.mp (a.same b); exact i
  | level => have := Lv.range i; omega
  | levels => rcases Lvs.range i with q | q <;> rw [q] at is <;> simp at is

/-- What stays after `Release` and is known in the whole table is known in the smaller one. -/
theorem Is.keep (h : Joined E j) (a : Agrees j nm) {t : W} {x : Thing} (i : Is (table j) nm t x) (l : t.toNat < j._nodesKept.toNat) : Is (table (released j)) nm t x :=
  Is.back (h.goodReleased nm a) (released_le (h.goodReleased nm a) h.keptNodes h.keptNumbers) i (by rw [released_node h.keptNodes l]; exact Is.kind i)

theorem Known.keep (h : Joined E j) (a : Agrees j nm) {c : ConstantInfo} {name : W} {k : Constant} (i : Known (table j) nm c name k) (levels : k.Levels.toNat < j._nodesKept.toNat) (type : k.Type.toNat < j._nodesKept.toNat)
    (value : k.Kind = 2#32 → k.Value.toNat < j._nodesKept.toNat) : Known (table (released j)) nm c name k :=
  ⟨i.isName, i.kind, Is.keep h a (x := .levels _) i.parameters levels, i.distinct, Is.keep h a (x := .term _) i.type type,
    fun q => by obtain ⟨cv, v, w, e, x⟩ := i.value q; exact ⟨cv, v, w, e, Is.keep h a (x := .term _) x (value q)⟩, i.operation⟩

/-- A constant of the environment is made known. -/
theorem know_joined (h : Joined E j) {c : ConstantInfo} (there : c ∈ E.consts) {name : W} {k : Constant} (pos : 0 < name.toNat) (low : name.toNat < 2 ^ 31)
    (ok : ∀ nm, Agrees j nm → Known (table j) nm c name k) (levels : k.Levels.toNat < j._nodesKept.toNat) (type : k.Type.toNat < j._nodesKept.toNat) (value : k.Kind = 2#32 → k.Value.toNat < j._nodesKept.toNat) (shape : E.find? c.name = some c → ∀ nm, Agrees j nm → ShapeOk E (V j) (nm name) k) :
    (j.SetConstant name k).ifReturns fun r => Joined E r ∧ V r = V j ∧ r._largo = j._largo ∧ r._unread = j._unread := by
  obtain ⟨nm0, a0⟩ := h.names
  obtain ⟨pins, ds, run, _, _⟩ := h.run
  have found := run.find there
  refine Outcome.ifReturns_mono (setConstant_is j name k pos low (h.good nm0 a0).constants.size) fun r ⟨cs, e, small, set⟩ => ?_
  subst e
  exact ⟨⟨h.largo, h.environment, h.run, h.someNames, h.roomNames, h.sizeNames, h.named, h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, h.unread,
    fun nm a => learn_good (h.good nm a) found small set (ok nm a),
    fun nm a => learn_good (m := released j) (h.goodReleased nm a) found small (fun x => (constant_same rfl x).trans ((set x).trans (by split; rfl; exact (constant_same rfl x)))) ((ok nm a).keep h a levels type value), h.pairs, fun nm a x q => by
      rw [set] at q ⊢
      split
      · rename_i e; subst e; exact shape found nm a
      · rename_i e; rw [ite_eq_right e] at q; exact h.shapes nm a x q⟩, rfl, rfl, rfl⟩

theorem learn_joined (h : Joined E j) (name levels type body : W) : (j.Learn name levels type body).ifReturns fun r => Joined E r.2 := by
  have rn := h.roomNames; have sn := h.sizeNames
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  have rk := h.keptNodes; have rr := g0.room; have rs := g0.size
  unfold Compiled.Diesis.Rules.Rules.Learn
  refine after (requireUnread_is h) fun _ ⟨c, cs, hu, suffix⟩ => ?_
  refine after (branch0 h hu (show 0 < 2 by decide)) fun q hc => ?_
  replace hc : At (V j) q (enc c) := hc
  have there : c ∈ E.consts := suffix.subset (by simp)
  refine after (branch0 h hc (constant_args c)) fun q' hd => ?_
  rw [part_constant] at hd
  extract_lets v1
  refine ask (fun p => ?_) (fun _ => h)
  refine ask (fun _ => ?_) (fun _ => trivial)
  refine after (branch0 h hd (show 0 < 3 by decide)) fun q3 hn => ?_
  rw [part_name] at hn
  refine ask (fun same => ?_) (fun _ => h)
  refine ask (fun _ => h) (fun low => ?_)
  refine after (branch1 h hd (show 1 < 3 by decide)) fun q4 hl => ?_
  rw [part_parameters] at hl
  refine after (areParameters_is h q4 levels hl) fun r5 ps => ?_
  refine ask (fun yes => ?_) (fun _ => h)
  obtain ⟨distinct, ps⟩ := ps yes
  rw [pairAt_is h, pairAt_is h]
  simp only [Outcome.value_bind]
  refine ask (fun t => ?_) (fun _ => h)
  simp only [g0.term, kind_is, isTerm_is, Outcome.value_bind]
  refine ask (fun tk => ?_) (fun _ => h)
  have tk := of_decide_eq_true tk
  refine after (branch2 h hd (show 2 < 3 by decide)) fun q8 ht => ?_
  rw [part_type] at ht
  refine ask (fun et => ?_) (fun _ => h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toInt_zero, not_or, Classical.not_not] at p low t
  have r1 := range32 name; have r2 := range32 j._nameCount; have r3 := range32 levels; have r4 := range32 j._nodesKept; have r5 := range32 (pair j type).Term
  have pos : 0 < name.toNat := by omega
  have isName : ∀ nm, Agrees j nm → nm name = c.name := fun nm a => by
    have there := a name (by intro z; subst z; simp at pos) (by omega)
    have e := there.same (show At (V j) (j._names.getD name.toNat 0#32) _ from same ▸ hn)
    exact Machine.enc_inj.mp e
  have typed : ∀ nm, Agrees j nm → Ex (table j) nm (pair j type).Term c.toConstantVal.type := fun nm a => by
    obtain ⟨x, i, v⟩ := h.pairs nm a type (by intro z; rw [z] at t; simp at t)
    exact thing_term i tk (et ▸ v) ht
  -- what is left when the kind and the value are settled
  have rest : ∀ kind value : W, (kind = 1#32 ∨ kind = 2#32) → (kind = 2#32 → value.toNat < j._nodesKept.toNat ∧ ∃ cv v w, c = .defnInfo cv v w ∧ ∀ nm, Agrees j nm → Ex (table j) nm value v) →
      ((j._largo.NameNumber (j._names.getD name.toNat 0#32)).bind fun r12 =>
        (Rules.SetConstant { j with _largo := r12.2 } name ⟨kind, levels, (pair j type).Term, value, if (14#32).slt r12.1 = true then 0#32 else r12.1, q, 4294967295#32⟩).bind fun r14 =>
          (r14._largo.Branch r14._unread 1#32).bind fun r15 => .value (true, { r14 with _unread := r15 }) : Outcome (Bool × M)).ifReturns fun r => Joined E r.2 := by
    intro kind value hk hv
    obtain ⟨n0, at0⟩ := h.named name (by intro z; subst z; simp at pos) (by omega)
    refine after (Machine.nameNumber_is h.largo h.environment at0) fun ⟨o, k⟩ ⟨⟨good, more⟩, n, en, num⟩ => ?_
    have h' := h.step good more
    have back : ∀ nm, Agrees { j with _largo := k } nm → Agrees j nm := fun nm a => h.agreesBack more.values a
    have hu' := hu.grow more.values
    refine after (know_joined h' there pos (by omega) (fun nm a => ⟨isName nm (back nm a), hk, ps nm (back nm a), distinct, typed nm (back nm a), fun q => ?_, fun q => ?_⟩) (by simp only; omega) (by simp only; omega) (fun q => (hv q).1)
      (fun found nm a => ⟨⟨c, by rw [isName nm (back nm a)]; exact found, hc.grow more.values⟩, fun s => absurd (show (4294967295#32).slt 0#32 = false from s) (by decide)⟩)) fun r ⟨hr, v, _, u⟩ => ?_
    · obtain ⟨_, cv, v, w, e, x⟩ := hv q; exact ⟨cv, v, w, e, x nm (back nm a)⟩
    · simp only at q ⊢
      split at q
      · exact absurd rfl q
      · rename_i few
        rw [ite_eq_right few, operation_name num q few]
        have there := back nm a name (by intro z; subst z; simp at pos) (by omega)
        exact congrArg some (Machine.enc_inj.mp (en.symm.trans (at0.same there)))
    · exact after (unread_others hr (c := c) (cs := cs) (by rw [v, u]; exact hu') suffix) fun _ ok => hr.withUnread ok
  refine ask (fun p7 => ?_) (fun _ => ?_)
  · refine ask (fun l7 => ?_) (fun _ => h)
    refine ask (fun vk => ?_) (fun _ => h)
    have vk := of_decide_eq_true vk
    refine after (Machine.tag_is h.largo hc) fun r13 ⟨vs, e13⟩ => ?_
    refine ask (fun one => ?_) (fun _ => h)
    subst one
    obtain ⟨cv, v, w, ec, pv⟩ := tag_definition c e13
    refine after (branch1 h hc (by rw [ec]; inside)) fun r14 hv => ?_
    rw [pv] at hv
    refine ask (fun ev => ?_) (fun _ => h)
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at p7 l7
    have r6 := range32 (pair j body).Term
    refine rest 2#32 _ (.inr rfl) fun _ => ⟨by omega, cv, v, w, ec, fun nm a => ?_⟩
    obtain ⟨x, i, y⟩ := h.pairs nm a body (by intro z; rw [z] at p7; simp at p7)
    exact thing_term i vk (ev ▸ y) hv
  · exact rest 1#32 _ (.inl rfl) fun q => absurd q (by decide)
end Allegro
