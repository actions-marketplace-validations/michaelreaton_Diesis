-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Given
import Functions
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-!
# What a machine holds

`Reachable.right`: whatever is asked of a machine, its tables stay in order, and its environment is one that con-leche's check has accepted, declaration by declaration.
-/

namespace Loop
open Machine (Val Code Does Gives program enc)
open ConLeche (Env Declaration NatOpPinSet PureRun)
abbrev Mach := Compiled.Diesis.Largo.Machine

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {C : Nat → Option Nat} {K : List Val} {P : List Code} {m : Mach}

/-- The object is in order. -/
structure Right (C : Nat → Option Nat) (K : List Val) (P : List Code) (m : Mach) : Prop where
  fixed : Fixed C K (Does P) m._runner
  tables : Tables m._runner._trees K (Does P) m._runner
  marks : Marks m._runner._trees m._given

/-- What has been declared is an environment that con-leche's check has accepted, declaration by declaration, with these pins and no axioms but the usual ones. -/
def Accepted (m : Mach) : Prop :=
  ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), Is m._runner._trees (enc E) m._environment ∧ PureRun Machine.limit false pins ds Env.empty E ∧
    (m._pins ≠ 0#32 → Is m._runner._trees (enc pins) m._pins) ∧ (m._pins = 0#32 → ds = [])

/-- One machine after another: the values stay, and so does what has been declared. -/
structure Keeps (C : Nat → Option Nat) (K : List Val) (P : List Code) (m k : Mach) : Prop where
  right : Right C K P k
  grows : Grows m._runner._trees k._runner._trees
  environment : k._environment = m._environment
  pins : k._pins = m._pins

theorem Accepted.keep {k : Mach} (h : Accepted m) (g : Keeps C K P m k) : Accepted k := by
  obtain ⟨E, pins, ds, a, r, b, c⟩ := h
  exact ⟨E, pins, ds, by rw [g.environment]; exact g.grows.is a, r, fun s => by rw [g.pins] at s ⊢; exact g.grows.is (b s), fun s => c (g.pins ▸ s)⟩

/-- The tables after a call, seen from there. -/
theorem Tables.here {T0 : TreeTable} {D : Giving} {r : Runner} (h : Tables T0 K D r) : Tables r._trees K D r := ⟨h.constants, h.trees, .refl _, h.answers, h.stack⟩
theorem Tables.with {T0 : TreeTable} {D : Giving} {r : Runner} (h : Tables T0 K D r) {t : TreeTable} (good : Good t) (grows : Grows r._trees t) : Tables t K D { r with _trees := t } :=
  ⟨fun k c e => (h.constants k c e).imp fun _ ⟨x, y⟩ => ⟨x, grows.is y⟩, good, .refl _, h.answers.more grows, h.stack⟩

/-! ### Making values -/

theorem Right.give (right : Right C K P m) {v : Val} {x : BitVec 32 × TreeTable} (made : Made m._runner._trees v x) :
    (Compiled.Diesis.Largo.Machine.Give { m with _runner := { m._runner with _trees := x.2 } } x.1).ifReturns fun y => Keeps C K P m y.2 ∧ Is y.2._runner._trees v y.1 := by
  refine Outcome.ifReturns_mono (give_ok (m := { m with _runner := { m._runner with _trees := x.2 } }) (right.marks.more made.grows) made.is) ?_
  rintro ⟨i, k⟩ ⟨rfl, g, rfl, marks⟩
  exact ⟨⟨⟨right.fixed.of_same rfl rfl rfl, right.tables.with made.good made.grows, marks⟩, made.grows, rfl, rfl⟩, made.is⟩

theorem number_keeps (right : Right C K P m) (n : BigInteger) : (m.Number n).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Number, Runner.Number, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  exact Outcome.ifReturns_mono (number_ok right.tables.trees n) fun x ⟨_, _, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree1_keeps (right : Right C K P m) (t a : BitVec 32) : (m.Tree1 t a).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Tree1, Runner.Tree1, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks a) ?_
  rintro _ ⟨rfl, v, is⟩
  exact Outcome.ifReturns_mono (tree1_ok right.tables.trees is) fun x ⟨_, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree2_keeps (right : Right C K P m) (t a b : BitVec 32) : (m.Tree2 t a b).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Tree2, Runner.Tree2, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks a) ?_
  rintro _ ⟨rfl, v, is⟩
  refine Outcome.ifReturns_mono (take_ok right.marks b) ?_
  rintro _ ⟨rfl, w, is'⟩
  exact Outcome.ifReturns_mono (tree2_ok right.tables.trees is is') fun x ⟨_, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree_keeps (right : Right C K P m) (t : BitVec 32) (branches : Array (BitVec 32)) (few : branches.size < 2 ^ 31) : (m.Tree t branches).ifReturns fun y => Keeps C K P m y.2 := by
  unfold Compiled.Diesis.Largo.Machine.Tree
  extract_lets v1
  have vn : v1.toNat = branches.size := toNat_ofNat (by omega)
  have vn' : (BitVec.ofNat 32 branches.size).toNat = branches.size := vn
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine loop_ifReturns (fun s => s.1.toNat ≤ branches.size ∧ s.2.size = branches.size ∧ ∃ vs : List Val, vs.length = s.1.toNat ∧ Listed m._runner._trees s.2 0 vs)
    ⟨by simp, by simp [vn], [], rfl, by intro j h; simp at h⟩ ?_
  rintro ⟨x, a⟩ ⟨le, size, vs, len, listed⟩
  dsimp only at le size len listed ⊢
  unfold Compiled.Diesis.Largo.Machine.Tree.loop1
  extract_lets v2
  refine ite_ok (fun lt => ?_) fun ge => ?_
  · obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    refine ite_ok (fun _ => ?_) fun _ => trivial
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (take_ok (m := m) right.marks _) ?_
    rintro _ ⟨rfl, v, is⟩
    refine ite_ok (fun room => ?_) fun _ => trivial
    refine ⟨by dsimp only; omega, by simpa using size, vs ++ [v], by simp [inc, len], fun j h => ?_⟩
    dsimp only
    by_cases e : j < vs.length
    · rw [List.getElem_append_left e, Array.getElem?_setIfInBounds_ne (by omega)]; exact listed j e
    · have : j = x.toNat := by simp at h; omega
      subst this
      refine ⟨_, by rw [Nat.zero_add, Array.getElem?_setIfInBounds_self_of_lt room], ?_⟩
      rw [List.getElem_append_right (by omega)]; simpa using is
  · rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    simp only [Outcome.bind_ifReturns, Runner.Tree, Outcome.value_ifReturns]
    have an : (BitVec.ofNat 32 a.size).toNat = a.size := toNat_ofNat (by omega)
    refine Outcome.ifReturns_mono (tree_ok (t := m._runner._trees) right.tables.trees (start := 0#32) listed (by omega) (by simp; omega)) fun y ⟨_, _, made⟩ => ?_
    exact Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem forget_keeps (right : Right C K P m) : m.Forget.ifReturns (Keeps C K P m) := by
  simp only [Compiled.Diesis.Largo.Machine.Forget, Runner.Forget, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (answers_new m._runner._trees (Does P)) fun a answers => ?_
  exact ⟨⟨right.fixed.of_same rfl rfl rfl, ⟨right.tables.constants, right.tables.trees, .refl _, answers, right.tables.stack⟩, right.marks⟩, .refl _, rfl, rfl⟩

/-! ### Checking -/

/-- One of the functions, run on values that are there. -/
theorem run_gives (right : Right C K P m) {f : BitVec 32} {values : Array (BitVec 32)} {vs : List Val} (args : Listed m._runner._trees values 0 vs) (len : vs.length = values.size) (size : values.size < 2 ^ 31) :
    (m._runner.Run f values).ifReturns fun x => ∃ w, Is x.2._trees w x.1 ∧ Does P f.toNat vs w ∧ Grows m._runner._trees x.2._trees ∧ Fixed C K (Does P) x.2 ∧ Tables x.2._trees K (Does P) x.2 :=
  Outcome.ifReturns_mono (run_ok right.fixed right.tables args len size) fun x h => by
    obtain ⟨w, is, does⟩ := h.value
    exact ⟨w, is, does, h.tables.old, h.fixed, h.tables.here⟩

theorem Right.after (right : Right C K P m) {r : Runner} (grows : Grows m._runner._trees r._trees) (fixed : Fixed C K (Does P) r) (tables : Tables r._trees K (Does P) r) (e p : BitVec 32) :
    Right C K P { m with _runner := r, _environment := e, _pins := p } := ⟨fixed, tables, right.marks.more grows⟩

/-- An answer that is no error has one branch: the value. -/
theorem answer_is {ε α : Type} [Machine.Enc ε] [Machine.Enc α] {x : Except ε α} {vs : List Val} (h : enc x = .con 1 vs) : ∃ a, x = .ok a ∧ vs = [enc a] := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by injection h with _ h; exact h.symm⟩

theorem runnerTag_ok {r : Runner} (good : Good r._trees) {v : Val} {i : BitVec 32} (h : Is r._trees v i) : (r.Tag i).ifReturns fun x => ∀ n, n < 2 ^ 22 → x = BitVec.ofNat 32 n → ∃ vs, v = .con n vs := tag_ok good h
theorem runnerBranch_ok {r : Runner} (good : Good r._trees) {tag : Nat} {vs : List Val} {i : BitVec 32} (h : Is r._trees (.con tag vs) i) {j : BitVec 32} (l : j.toNat < vs.length) : (r.Branch i j).ifReturns fun x => Is r._trees vs[j.toNat] x := branch_ok good h l

theorem usePins_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) (accepted : Accepted m) (i : BitVec 32) : (m.UsePins i).ifReturns fun k => Right C K P k ∧ Accepted k := by
  obtain ⟨E, pins, ds, a, r, _, none⟩ := accepted
  unfold Compiled.Diesis.Largo.Machine.UsePins
  refine ite_ok (fun first => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine ite_ok (fun _ => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (run_gives right (vs := [v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_1 := by
    have e : P[1]? = program 1 := congrFun hP 1
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_readPins hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ite_ok (fun one => ?_) fun _ => trivial
  obtain ⟨vs, e⟩ := shape 1 (by decide) one
  obtain ⟨new, _, rfl⟩ := answer_is (ew.symm.trans e)
  rw [e] at isw
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hp => ?_
  cases none first
  cases r
  exact ⟨right.after grows fixed tables _ _, Env.empty, new, [], grows.is a, .nil _, fun _ => hp, fun _ => rfl⟩

theorem declare_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) (accepted : Accepted m) (i : BitVec 32) : (m.Declare i).ifReturns fun k => Right C K P k.2 ∧ Accepted k.2 := by
  obtain ⟨E, pins, ds, a, r, hp, no⟩ := accepted
  unfold Compiled.Diesis.Largo.Machine.Declare
  refine ite_ok (fun _ => trivial) fun some => ?_
  refine ite_ok (fun _ => ?_) fun _ => trivial
  refine ite_ok (fun _ => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine ite_ok (fun _ => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (run_gives right (vs := [enc pins, enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, hp some⟩
    | 1, _ => exact ⟨_, by simp, a⟩
    | 2, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_0 := by
    have e : P[0]? = program 0 := congrFun hP 0
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_check hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ite_ok (fun one => ?_) fun _ => ?_
  · obtain ⟨vs, e⟩ := shape 1 (by decide) one
    obtain ⟨new, ok, rfl⟩ := answer_is (ew.symm.trans e)
    obtain ⟨d, _, checked⟩ := Machine.check_ok ok
    rw [e] at isw
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hn => ?_
    exact ⟨right.after grows fixed tables _ _, new, pins, ds ++ [d], hn, r.append (.cons checked (.nil _)), fun s => grows.is (hp s), fun s => absurd s some⟩
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (any_ifReturns _) fun p _ => ?_
    exact ⟨right.after grows fixed tables _ _, E, pins, ds, grows.is a, r, fun s => grows.is (hp s), no⟩

/-- Whether a declaration is stored in an environment. -/
theorem stores_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) {E : Env} (a : Is m._runner._trees (enc E) m._environment) (i : BitVec 32) :
    (m.Stores i).ifReturns fun x => Keeps C K P m x.2 ∧ (x.1 = true → ∃ d : Declaration, Is m._runner._trees (enc d) i ∧ Machine.Stored E d) := by
  unfold Compiled.Diesis.Largo.Machine.Stores
  refine ite_ok (fun _ => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine ite_ok (fun _ => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (run_gives right (vs := [enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, a⟩
    | 1, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_2 := by
    have e : P[2]? = program 2 := congrFun hP 2
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_checkStored hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ⟨⟨right.after grows fixed tables _ _, grows, rfl, rfl⟩, fun one => ?_⟩
  obtain ⟨vs, e⟩ := shape 1 (by decide) (of_decide_eq_true one)
  obtain ⟨_, ok, _⟩ := answer_is (ew.symm.trans e)
  obtain ⟨d, rfl, there⟩ := Machine.checkStored_ok ok
  exact ⟨d, is, Machine.stores_is there⟩
end Loop
