-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Program
import Lists
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
Whatever is asked of a machine, what it holds as accepted is what con-leche's check accepts.
-/

namespace Machine
open ConLeche (Env Declaration NatOpPinSet PureRun)
variable {P : List Code} {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### The methods that make values, and `Forget` -/

theorem withValue (good : Good P m) {x : Outcome (BitVec 32 × ValueTable)} {claim : BitVec 32 × ValueTable → Prop} (h : x.ifReturns claim) (g : ∀ r, claim r → ∃ v, GivesValue m._values r v) :
    (x.bind fun r => .value (r.1, { m with _values := r.2 })).ifReturns (Keeps P m) :=
  after h fun r c => by obtain ⟨v, g⟩ := g r c; exact good.more g.good g.keeps

theorem number_keeps (good : Good P m) (n : BigInteger) : (m.Number n).ifReturns (Keeps P m) := withValue good (number_gives good.values n) fun _ ⟨_, _, g⟩ => ⟨_, g⟩
theorem tree_keeps (good : Good P m) (t l : BitVec 32) : (m.Tree t l).ifReturns (Keeps P m) := withValue good (tree_gives good.values t l) fun _ ⟨_, _, _, g⟩ => ⟨_, g⟩
theorem nothing_keeps (good : Good P m) : m.Nothing.ifReturns (Keeps P m) := withValue good (nothing_gives good.values) fun _ g => ⟨_, g⟩
theorem listed_keeps (good : Good P m) (a l : BitVec 32) : (m.Listed a l).ifReturns (Keeps P m) := withValue good (listed_gives good.values a l) fun _ ⟨_, _, _, _, g⟩ => ⟨_, g⟩
theorem forget_keeps (good : Good P m) : m.Forget.ifReturns fun k => Good P k ∧ Grows m k :=
  ⟨⟨good.values, good.codes, good.functions, by simp, fun i e h => by simp at h, good.fewCodes⟩, List.prefix_refl _, rfl, rfl⟩

/-! ### The two that use a fact -/

/-- What an answer holds that is no error. -/
theorem answer_is (good : Good P m) (i : BitVec 32) {v : Val} (h : At m._values._nodes i v) : (m.Answer i).ifReturns fun j => ∃ w, v = .con 1 [w] ∧ At m._values._nodes j w := by
  unfold Compiled.Diesis.Largo.Machine.Answer
  refine after (get_tree good i) fun t ⟨_, vs, a, l⟩ => ?_
  cases h.same a
  rw [Outcome.bind_ifReturns, fits_iff]
  intro one
  have one := of_decide_eq_true one
  refine after (get_listed good t.Second) fun q ⟨w, ws, b, b1, b2⟩ => ?_
  cases l.at.same b
  refine after (get_nothing m q.Second) fun _ none => ?_
  cases b2.at.same none
  exact ⟨w, by rw [one]; rfl, b1⟩

/-- The answers of nobody are right. -/
theorem silent_answers (ops : ConLeche.CheckerOps ConLeche.CheckM) : Answers silent ops := by constructor <;> intros <;> contradiction

theorem gives_check (hP : (fun i => P[i]?) = program) {pins : List NatOpPinSet} {env : Env} {tree v : Val} {t : Nat}
    (g : Gives P (.con t [enc pins, enc env, tree]) code_0 v) : v = enc (check pins env tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_0 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n pins env tree v g
theorem gives_readPins (hP : (fun i => P[i]?) = program) {tree v : Val} {t : Nat} (g : Gives P (.con t [tree]) code_1 v) : v = enc (readPins tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_1 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n tree v g

theorem ok_of_enc {ε α : Type} [Enc ε] [Enc α] {x : Except ε α} {w : Val} (h : Val.con 1 [w] = enc x) : ∃ a, x = .ok a ∧ w = enc a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by injection h with _ h; injection h⟩

theorem env0 : Env0 = enc Env.empty := rfl

/-- What has been declared is an environment that con-leche's check has accepted, declaration by declaration, with these pins and no axioms but the usual ones. -/
def Accepted (m : Mach) : Prop :=
  ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), At m._values._nodes m._environment (enc E) ∧ PureRun limit false pins ds Env.empty E ∧
    (m._pins.slt 0#32 = false → At m._values._nodes m._pins (enc pins)) ∧ (m._pins.slt 0#32 = true → ds = [])

theorem Accepted.grows {k : Mach} (h : Accepted m) (g : Grows m k) : Accepted k := by
  obtain ⟨E, pins, ds, a, r, b, c⟩ := h
  exact ⟨E, pins, ds, by rw [g.environment]; exact a.more g.values, r, fun s => by rw [g.pins] at s ⊢; exact (b s).more g.values, fun s => c (g.pins ▸ s)⟩

theorem usePins_accepted (good : Good P m) (hP : (fun i => P[i]?) = program) (h : Accepted m) (fact : BitVec 32) : (m.UsePins fact).ifReturns fun k => Good P k ∧ Accepted k := by
  obtain ⟨E, pins, ds, a, r, _, none⟩ := h
  unfold Compiled.Diesis.Largo.Machine.UsePins
  refine ask (fun hx => ?_) (fun _ => trivial)
  extract_lets f next1
  obtain ⟨r1, c1, v1, l1, d1, w1, g1⟩ := get_fact good hx { Locals := 0#32, Code := 0#32, Value := 0#32 }
  refine ask (fun first => ?_) (fun _ => trivial)
  refine ask (fun hf => ?_) (fun _ => trivial)
  show ((Compiled.Diesis.Largo.Machine.Fits _).bind _).ifReturns _
  rw [Outcome.bind_ifReturns, fits_iff]
  intro code
  have code := of_decide_eq_true code
  refine after (get_listed good f.Locals) fun q ⟨v, vs, b, b1, b2⟩ => ?_
  cases l1.same b
  refine after (get_nothing m q.Second) fun _ e => ?_
  cases b2.at.same e
  refine after (answer_is good f.Value w1) fun j ⟨w, ew, hw⟩ => ?_
  subst ew
  obtain ⟨c, fc, fp⟩ := good.functions _ _ (getElem?_of_getD hf 0#32)
  cases d1.same (code ▸ fc)
  have : c1 = code_1 := by
    have e : P[1]? = program 1 := congrFun hP 1
    exact Option.some.inj (fp.symm.trans (e.trans rfl))
  subst this
  obtain ⟨new, _, ew⟩ := ok_of_enc (gives_readPins hP g1)
  cases none first
  cases r
  exact ⟨⟨good.values, good.codes, good.functions, good.few, good.facts, good.fewCodes⟩, Env.empty, new, [], a, .nil _, fun _ => ew ▸ hw, fun _ => rfl⟩

theorem declare_accepted (good : Good P m) (hP : (fun i => P[i]?) = program) (h : Accepted m) (fact : BitVec 32) : (m.Declare fact).ifReturns fun k => Good P k ∧ Accepted k := by
  obtain ⟨E, pins, ds, a, r, hp, _⟩ := h
  unfold Compiled.Diesis.Largo.Machine.Declare
  refine ask (fun hx => ?_) (fun _ => trivial)
  extract_lets f next1
  obtain ⟨r1, c1, v1, l1, d1, w1, g1⟩ := get_fact good hx { Locals := 0#32, Code := 0#32, Value := 0#32 }
  refine ask (fun first => trivial) (fun some => ?_)
  have some : m._pins.slt 0#32 = false := by simpa using some
  refine ask (fun hf => ?_) (fun _ => trivial)
  show ((Compiled.Diesis.Largo.Machine.Fits _).bind _).ifReturns _
  rw [Outcome.bind_ifReturns, fits_iff]
  intro code
  have code := of_decide_eq_true code
  refine after (get_listed good f.Locals) fun q ⟨v, vs, b, b1, b2⟩ => ?_
  cases l1.same b
  refine after (get_listed good q.Second) fun q' ⟨v', vs', b', b1', b2'⟩ => ?_
  cases b2.at.same b'
  refine after (get_listed good q'.Second) fun q'' ⟨v'', vs'', b'', b1'', b2''⟩ => ?_
  cases b2'.at.same b''
  refine after (get_nothing m q''.Second) fun _ e => ?_
  cases b2''.at.same e
  rw [Outcome.bind_ifReturns, fits_iff]
  intro same
  simp only [Bool.and_eq_true, decide_eq_true_eq] at same
  cases (same.1 ▸ b1).same (hp some)
  cases (same.2 ▸ b1').same a
  refine after (answer_is good f.Value w1) fun j ⟨w, ew, hw⟩ => ?_
  subst ew
  obtain ⟨c, fc, fp⟩ := good.functions _ _ (getElem?_of_getD hf 0#32)
  cases d1.same (code ▸ fc)
  have : c1 = code_0 := by
    have e : P[0]? = program 0 := congrFun hP 0
    exact Option.some.inj (fp.symm.trans (e.trans rfl))
  subst this
  obtain ⟨new, ok, ew⟩ := ok_of_enc (gives_check hP g1)
  obtain ⟨d, _, checked⟩ := check_ok ok
  exact ⟨⟨good.values, good.codes, good.functions, good.few, good.facts, good.fewCodes⟩, new, pins, ds ++ [d], ew ▸ hw, r.append (.cons checked (.nil _)), hp, fun h => by rw [some] at h; cases h⟩

end Machine

/-! ### Every machine -/

namespace Machine
open ConLeche (Env)

/-- What can be done with a machine: a start, and then the public methods that change it, in any order and with any numbers. The others only tell something. -/
inductive Reachable (start : Outcome Mach) : Mach → Prop
  | new {m} : start = .value m → Reachable start m
  | number {m n i k} : Reachable start m → m.Number n = .value (i, k) → Reachable start k
  | tree {m t l i k} : Reachable start m → m.Tree t l = .value (i, k) → Reachable start k
  | nothing {m i k} : Reachable start m → m.Nothing = .value (i, k) → Reachable start k
  | listed {m a l i k} : Reachable start m → m.Listed a l = .value (i, k) → Reachable start k
  | forget {m k} : Reachable start m → m.Forget = .value k → Reachable start k
  | localGives {m a b i k} : Reachable start m → m.LocalGives a b = .value (i, k) → Reachable start k
  | quoteGives {m a b i k} : Reachable start m → m.QuoteGives a b = .value (i, k) → Reachable start k
  | nothingGives {m a b i k} : Reachable start m → m.NothingGives a b = .value (i, k) → Reachable start k
  | listedGives {m a b c i k} : Reachable start m → m.ListedGives a b c = .value (i, k) → Reachable start k
  | listGives {m a b others c i k} : Reachable start m → m.ListGives a b others c = .value (i, k) → Reachable start k
  | buildGives {m a b i k} : Reachable start m → m.BuildGives a b = .value (i, k) → Reachable start k
  | chooseGives {m a b c i k} : Reachable start m → m.ChooseGives a b c = .value (i, k) → Reachable start k
  | countGivesForZero {m a b c i k} : Reachable start m → m.CountGivesForZero a b c = .value (i, k) → Reachable start k
  | countGivesForOthers {m a b c i k} : Reachable start m → m.CountGivesForOthers a b c = .value (i, k) → Reachable start k
  | letGives {m a b c i k} : Reachable start m → m.LetGives a b c = .value (i, k) → Reachable start k
  | callGives {m a b c i k} : Reachable start m → m.CallGives a b c = .value (i, k) → Reachable start k
  | operateGives {m a b i k} : Reachable start m → m.OperateGives a b = .value (i, k) → Reachable start k
  | usePins {m a k} : Reachable start m → m.UsePins a = .value k → Reachable start k
  | declare {m a k} : Reachable start m → m.Declare a = .value k → Reachable start k

/-- Where nothing can start, there is no machine. -/
theorem Reachable.never {start : Outcome Mach} (none : ∀ m, start ≠ .value m) {m : Mach} : ¬Reachable start m := by
  intro h; induction h with
  | new e => exact none _ e
  | _ => assumption

theorem of_ifReturns {α : Type} {x : Outcome α} {claim : α → Prop} {a : α} (h : x.ifReturns claim) (e : x = .value a) : claim a := by subst e; exact h

theorem Reachable.accepted {words : Array (BitVec 32)} (few : words.size < 2 ^ 31) {s : Loaded} (loaded : run (words.toList.map BitVec.toNat) ⟨[], [], []⟩ = some s)
    (hP : (fun i => s.functions[i]?) = program) {m : Mach} (h : Reachable (Compiled.Diesis.Largo.Machine.new words) m) : Good s.functions m ∧ Accepted m := by
  have step : ∀ {m k : Mach} {i : BitVec 32} {x : Outcome (BitVec 32 × Mach)}, Good s.functions m ∧ Accepted m → x.ifReturns (Keeps s.functions m) → x = .value (i, k) → Good s.functions k ∧ Accepted k :=
    fun a h e => have r := of_ifReturns h e; ⟨r.1, a.2.grows r.2⟩
  induction h with
  | new e =>
    obtain ⟨s', l, good, _, _, pins, env⟩ := of_ifReturns (new_made words few) e
    rw [loaded] at l; cases l
    exact ⟨good, Env.empty, [], [], env0 ▸ env, .nil _, fun h => by rw [pins] at h; exact absurd h (by decide), fun _ => rfl⟩
  | number _ e ih => exact step ih (number_keeps ih.1 _) e
  | tree _ e ih => exact step ih (tree_keeps ih.1 _ _) e
  | nothing _ e ih => exact step ih (nothing_keeps ih.1) e
  | listed _ e ih => exact step ih (listed_keeps ih.1 _ _) e
  | forget _ e ih => have r := of_ifReturns (forget_keeps ih.1) e; exact ⟨r.1, ih.2.grows r.2⟩
  | localGives _ e ih => exact step ih (Machine.localGives ih.1 _ _) e
  | quoteGives _ e ih => exact step ih (Machine.quoteGives ih.1 _ _) e
  | nothingGives _ e ih => exact step ih (Machine.nothingGives ih.1 _ _) e
  | listedGives _ e ih => exact step ih (Machine.listedGives ih.1 _ _ _) e
  | listGives _ e ih => exact step ih (Machine.listGives ih.1 _ _ _ _) e
  | buildGives _ e ih => exact step ih (Machine.buildGives ih.1 _ _) e
  | chooseGives _ e ih => exact step ih (Machine.chooseGives ih.1 _ _ _) e
  | countGivesForZero _ e ih => exact step ih (Machine.countGivesForZero ih.1 _ _ _) e
  | countGivesForOthers _ e ih => exact step ih (Machine.countGivesForOthers ih.1 _ _ _) e
  | letGives _ e ih => exact step ih (Machine.letGives ih.1 _ _ _) e
  | callGives _ e ih => exact step ih (Machine.callGives ih.1 _ _ _) e
  | operateGives _ e ih => exact step ih (Machine.operateGives ih.1 _ _) e
  | usePins _ e ih => have r := of_ifReturns (usePins_accepted ih.1 hP ih.2 _) e; exact r
  | declare _ e ih => have r := of_ifReturns (declare_accepted ih.1 hP ih.2 _) e; exact r
end Machine
