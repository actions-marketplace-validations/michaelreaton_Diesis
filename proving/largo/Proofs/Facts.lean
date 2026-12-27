-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import ValueNodes
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
Which program a number stands for, what a fact says, and what is true of every machine.
-/

namespace Machine
abbrev Mach := Compiled.Diesis.Largo.Machine

/-! ### What a program gives, without the count of nested calls -/

/-- Nobody answers questions. -/
def silent : Oracle := fun _ _ _ => False
/-- With these locals, the branches of `r`, the program `c` gives `v`. The functions are those of `P`. -/
def Gives (P : List Code) (r : Val) (c : Code) (v : Val) : Prop := ∃ n, Ev (fun i => P[i]?) silent n r.args c v

theorem Ev.more {T : Nat → Option Code} {O : Oracle} {n : Nat} {ρ : List Val} {c : Code} {v : Val} (h : Ev T O n ρ c v) : ∀ m, n ≤ m → Ev T O m ρ c v := by
  refine Ev.rec (motive_1 := fun n ρ c v _ => ∀ m, n ≤ m → Ev T O m ρ c v) (motive_2 := fun n ρ c v _ => ∀ m, n ≤ m → EvL T O m ρ c v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun e m _ => .var e
  · exact fun m _ => .quote
  · exact fun _ ih m l => .con (ih m l)
  · exact fun _ e _ ih1 ih2 m l => .case (ih1 m l) e (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .zero (ih1 m l) (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .succ (ih1 m l) (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .lete (ih1 m l) (ih2 m l)
  · intro n ρ f cs vs b v _ e _ ih1 ih2 m l
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .call (ih1 _ l) e (ih2 _ (by omega))
  · exact fun _ g ih m l => .prim (ih m l) g
  · exact fun _ g ih m l => .ask (ih m l) g
  · exact fun m _ => .nil
  · exact fun _ _ ih1 ih2 m l => .cons (ih1 m l) (ih2 m l)

section
variable {P : List Code} {r r' : Val}
theorem Gives.both {c d : Code} {v w : Val} (a : Gives P r c v) (b : Gives P r' d w) :
    ∃ n, Ev (fun i => P[i]?) silent n r.args c v ∧ Ev (fun i => P[i]?) silent n r'.args d w := by
  obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b
  exact ⟨max n m, a.more _ (Nat.le_max_left ..), b.more _ (Nat.le_max_right ..)⟩
theorem Gives.list {t : Nat} {cs : List Code} {w : Val} : Gives P r (.con t cs) w → ∃ vs, w = .con t vs := by
  rintro ⟨n, e⟩; cases e; exact ⟨_, rfl⟩
theorem Gives.local {i : Nat} {v : Val} (h : r.args[i]? = some v) : Gives P r (.var i) v := ⟨0, .var h⟩
theorem Gives.quote {v : Val} : Gives P r (.quote v) v := ⟨0, .quote⟩
theorem Gives.nothing : Gives P r (.con 0 []) (.con 0 []) := ⟨0, .con .nil⟩
theorem Gives.listed {c cs v vs} (a : Gives P r c v) (b : Gives P r (.con 0 cs) (.con 0 vs)) : Gives P r (.con 0 (c :: cs)) (.con 0 (v :: vs)) := by
  obtain ⟨n, a, b⟩ := a.both b
  cases b with | con b => exact ⟨n, .con (.cons a b)⟩
theorem Gives.build {t cs vs} (a : Gives P r (.con 0 cs) (.con 0 vs)) : Gives P r (.con t cs) (.con t vs) := by
  obtain ⟨n, a⟩ := a
  cases a with | con a => exact ⟨n, .con a⟩
theorem Gives.choose {c t vs alts b v} (a : Gives P r c (.con t vs)) (h : alts[t]? = some b) (g : Gives P r' b v) (e : r'.args = vs ++ r.args) : Gives P r (.case c alts) v := by
  obtain ⟨n, a, g⟩ := a.both g
  exact ⟨n, .case a h (e ▸ g)⟩
theorem Gives.zero {c z s v} (a : Gives P r c (.num 0)) (g : Gives P r z v) : Gives P r (.natCase c z s) v := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .zero a g⟩
theorem Gives.succ {c z s m v} (a : Gives P r c (.num (m + 1))) (g : Gives P r' s v) (e : r'.args = .num m :: r.args) : Gives P r (.natCase c z s) v := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .succ a (e ▸ g)⟩
theorem Gives.lete {c b v w} (a : Gives P r c v) (g : Gives P r' b w) (e : r'.args = v :: r.args) : Gives P r (.lete c b) w := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .lete a (e ▸ g)⟩
theorem Gives.call {f cs vs b v} (a : Gives P r (.con 0 cs) (.con 0 vs)) (h : P[f]? = some b) (g : Gives P (.con 0 vs) b v) : Gives P r (.call f cs) v := by
  obtain ⟨n, a, g⟩ := a.both g
  cases a.more (n + 1) (by omega) with | con a => exact ⟨n + 1, .call a h g⟩
theorem Gives.prim {p : Prim} {cs vs v} (a : Gives P r (.con 0 cs) (.con 0 vs)) (h : p.Gives vs v) : Gives P r (.prim p cs) v := by
  obtain ⟨n, a⟩ := a
  cases a with | con a => exact ⟨n, .prim a h⟩
end

/-! ### Which program a number stands for -/

def primAt (n : Nat) : Option Prim :=
  [Prim.eq, .add, .sub, .mul, .div, .mod, .lt, .le, .max, .min, .pow, .gcd, .land, .lor, .xor, .shl, .shr, .log, .tag, .part, .asNumber, .find][n]?

/-- The program that these parts make. A list stands for the program that builds the tree with the tag zero of them. -/
inductive IsCode (N : Array ValueNode) (C : Array CodeNode) : CodeNode → Code → Prop
  | var {n} : n.Kind = 0#32 → IsCode N C n (.var n.First.toNat)
  | quote {n v} : n.Kind = 1#32 → At N n.First v → IsCode N C n (.quote v)
  | con {n l cs} : n.Kind = 2#32 → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → IsCode N C n (.con n.First.toNat cs)
  | case {n a c l cs} : n.Kind = 3#32 → C[n.First.toNat]? = some a → IsCode N C a c → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → IsCode N C n (.case c cs)
  | natCase {n a c b z d s} : n.Kind = 4#32 → C[n.First.toNat]? = some a → IsCode N C a c → C[n.Second.toNat]? = some b → IsCode N C b z → C[n.Third.toNat]? = some d → IsCode N C d s →
      IsCode N C n (.natCase c z s)
  | lete {n a c b z} : n.Kind = 5#32 → C[n.First.toNat]? = some a → IsCode N C a c → C[n.Second.toNat]? = some b → IsCode N C b z → IsCode N C n (.lete c z)
  | call {n l cs} : n.Kind = 6#32 → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → IsCode N C n (.call n.First.toNat cs)
  | prim {n l cs p} : n.Kind = 7#32 → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → primAt n.First.toNat = some p → IsCode N C n (.prim p cs)
  | noPrim {n l cs} : n.Kind = 7#32 → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → primAt n.First.toNat = none → IsCode N C n .stuck
  | nothing {n} : n.Kind = 8#32 → IsCode N C n (.con 0 [])
  | listed {n a c l cs} : n.Kind = 9#32 → C[n.First.toNat]? = some a → IsCode N C a c → C[n.Second.toNat]? = some l → IsCode N C l (.con 0 cs) → IsCode N C n (.con 0 (c :: cs))
  | never {n} : n.Kind = 10#32 → IsCode N C n .stuck

/-- The number `i` stands for this program. -/
def CodeAt (N : Array ValueNode) (C : Array CodeNode) (i : BitVec 32) (c : Code) : Prop := ∃ n, C[i.toNat]? = some n ∧ IsCode N C n c

section
variable {N M : Array ValueNode} {C D : Array CodeNode}
theorem IsCode.more (h : N.toList <+: M.toList) (g : C.toList <+: D.toList) {n : CodeNode} {c : Code} (is : IsCode N C n c) : IsCode M D n c := by
  induction is with
  | var k => exact .var k
  | quote k a => exact .quote k (a.more h)
  | con k e _ ih => exact .con k (getElem?_prefix g e) ih
  | case k e _ f _ ih1 ih2 => exact .case k (getElem?_prefix g e) ih1 (getElem?_prefix g f) ih2
  | natCase k e _ f _ f' _ ih1 ih2 ih3 => exact .natCase k (getElem?_prefix g e) ih1 (getElem?_prefix g f) ih2 (getElem?_prefix g f') ih3
  | lete k e _ f _ ih1 ih2 => exact .lete k (getElem?_prefix g e) ih1 (getElem?_prefix g f) ih2
  | call k e _ ih => exact .call k (getElem?_prefix g e) ih
  | prim k e _ p ih => exact .prim k (getElem?_prefix g e) ih p
  | noPrim k e _ p ih => exact .noPrim k (getElem?_prefix g e) ih p
  | nothing k => exact .nothing k
  | listed k e _ f _ ih1 ih2 => exact .listed k (getElem?_prefix g e) ih1 (getElem?_prefix g f) ih2
  | never k => exact .never k
theorem CodeAt.more (h : N.toList <+: M.toList) (g : C.toList <+: D.toList) {i : BitVec 32} {c : Code} : CodeAt N C i c → CodeAt M D i c :=
  fun ⟨n, e, is⟩ => ⟨n, getElem?_prefix g e, is.more h g⟩

theorem IsCode.same {n : CodeNode} {c d : Code} (a : IsCode N C n c) (b : IsCode N C n d) : c = d := by
  induction a generalizing d with
  | quote k a => cases b <;> first | (rename_i b; rw [a.same b]; done) | (simp_all; done)
  | _ => cases b <;> first | rfl | (simp_all; done) | (simp_all; grind)
theorem CodeAt.same {i : BitVec 32} {c d : Code} : CodeAt N C i c → CodeAt N C i d → c = d := by
  rintro ⟨n, e, a⟩ ⟨m, f, b⟩; rw [e] at f; cases f; exact a.same b
end

/-! ### What is true of every machine -/

/-- With the locals, the program gives the value. -/
def FactOk (P : List Code) (N : Array ValueNode) (C : Array CodeNode) (e : Evaluation) : Prop :=
  ∃ r c v, At N e.Locals r ∧ CodeAt N C e.Code c ∧ At N e.Value v ∧ Gives P r c v

structure Good (P : List Code) (m : Mach) : Prop where
  values : GoodValues m._values
  codes : ∀ i : BitVec 32, i.toNat < m._code.size → ∃ c, CodeAt m._values._nodes m._code i c
  functions : ∀ (i : Nat) (k : BitVec 32), m._functions[i]? = some k → ∃ c, CodeAt m._values._nodes m._code k c ∧ P[i]? = some c
  few : m._facts.size ≤ 2 ^ 28
  facts : ∀ (i : Nat) (e : Evaluation), m._facts[i]? = some e → FactOk P m._values._nodes m._code e
  fewCodes : m._code.size ≤ 2 ^ 28

/-- What there was is still there, and nothing else has been declared. -/
structure Grows (m k : Mach) : Prop where
  values : m._values._nodes.toList <+: k._values._nodes.toList
  pins : k._pins = m._pins
  environment : k._environment = m._environment

variable {P : List Code} {m : Mach}

theorem Grows.refl (m : Mach) : Grows m m := ⟨List.prefix_refl _, rfl, rfl⟩
theorem Grows.trans {a b c : Mach} (h : Grows a b) (g : Grows b c) : Grows a c := ⟨h.values.trans g.values, g.pins.trans h.pins, g.environment.trans h.environment⟩

theorem FactOk.more {N M : Array ValueNode} {C : Array CodeNode} (h : N.toList <+: M.toList) {e : Evaluation} : FactOk P N C e → FactOk P M C e :=
  fun ⟨r, c, v, a, b, d, g⟩ => ⟨r, c, v, a.more h, b.more h (List.prefix_refl _), d.more h, g⟩

theorem Good.more (good : Good P m) {t : ValueTable} (values : GoodValues t) (h : m._values._nodes.toList <+: t._nodes.toList) :
    Good P { m with _values := t } ∧ Grows m { m with _values := t } :=
  ⟨⟨values, fun i hi => (good.codes i hi).imp fun _ => CodeAt.more h (List.prefix_refl _),
    fun i k e => (good.functions i k e).imp fun _ g => ⟨g.1.more h (List.prefix_refl _), g.2⟩, good.few, fun i e f => (good.facts i e f).more h, good.fewCodes⟩, h, rfl, rfl⟩

/-- Every way to a new fact ends here. -/
theorem state_gives (good : Good P m) {l c v : BitVec 32} (ok : FactOk P m._values._nodes m._code ⟨l, c, v⟩) :
    (m.State l c v).ifReturns fun r => Good P r.2 ∧ Grows m r.2 := by
  have few := good.few
  simp only [Compiled.Diesis.Largo.Machine.State, Compiled.Diesis.Largo.Machine.Fits, Evaluation.new, Outcome.value_bind, Outcome.bind_ifReturns]
  split
  case isFalse => trivial
  rename_i room
  rw [slt_of (by rw [toNat_ofNat (by omega)]; omega) (by decide), toNat_ofNat (by omega)] at room
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at room
  refine ⟨⟨good.values, good.codes, good.functions, by simp; omega, fun i e h => ?_, good.fewCodes⟩, List.prefix_refl _, rfl, rfl⟩
  simp only [Array.getElem?_push] at h
  split at h
  · cases h; exact ok
  · exact good.facts i e h

/-! ### Looking something up -/

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem fits_iff (b : Bool) (claim : Unit → Prop) : (Compiled.Diesis.Largo.Machine.Fits b).ifReturns claim ↔ (b = true → claim ()) := by
  simp only [Compiled.Diesis.Largo.Machine.Fits]; split <;> simp_all

theorem get_node (m : Mach) (i kind : BitVec 32) : (m.GetValue i kind).ifReturns fun n => m._values._nodes[i.toNat]? = some n ∧ n.Kind = kind := by
  simp only [Compiled.Diesis.Largo.Machine.GetValue, ValueTable.Node, Outcome.bind_ifReturns, fits_iff]
  split
  case isFalse => trivial
  rename_i inside
  simp only [Outcome.value_ifReturns, decide_eq_true_eq]
  exact fun k => ⟨getElem?_of_getD inside _, k⟩

theorem Good.at (good : Good P m) {i : BitVec 32} {n : ValueNode} (h : m._values._nodes[i.toNat]? = some n) : ∃ v, Is m._values._nodes n v := by
  obtain ⟨v, k, e, is⟩ := good.values.each i (Array.getElem?_eq_some_iff.mp h).1
  rw [h] at e; cases e; exact ⟨v, is⟩

theorem get_number (good : Good P m) (i : BitVec 32) : (m.GetValue i 0#32).ifReturns fun n => ∃ k : Nat, n.Number.value = k ∧ At m._values._nodes i (.num k) := by
  refine Outcome.ifReturns_mono (get_node m i _) fun n ⟨e, k⟩ => ?_
  obtain ⟨v, is⟩ := good.at e
  have is' := is
  cases is with
  | number _ h => exact ⟨_, h, n, e, is'⟩
  | _ => simp_all
theorem get_tree (good : Good P m) (i : BitVec 32) :
    (m.GetValue i 1#32).ifReturns fun n => n.First.toNat < 2 ^ 31 ∧ ∃ vs, At m._values._nodes i (.con n.First.toNat vs) ∧ ListAt m._values._nodes n.Second vs := by
  refine Outcome.ifReturns_mono (get_node m i _) fun n ⟨e, k⟩ => ?_
  obtain ⟨v, is⟩ := good.at e
  have is' := is
  cases is with
  | tree _ s a z b => exact ⟨s, _, ⟨n, e, is'⟩, _, a, z, b⟩
  | _ => simp_all
theorem get_nothing (m : Mach) (i : BitVec 32) : (m.GetValue i 2#32).ifReturns fun _ => At m._values._nodes i (.con 0 []) := by
  refine Outcome.ifReturns_mono (get_node m i _) fun n ⟨e, k⟩ => ⟨n, e, .nothing k⟩
theorem get_listed (good : Good P m) (i : BitVec 32) :
    (m.GetValue i 3#32).ifReturns fun n => ∃ v vs, At m._values._nodes i (.con 0 (v :: vs)) ∧ At m._values._nodes n.First v ∧ ListAt m._values._nodes n.Second vs := by
  refine Outcome.ifReturns_mono (get_node m i _) fun n ⟨e, k⟩ => ?_
  obtain ⟨v, is⟩ := good.at e
  have is' := is
  cases is with
  | listed _ a b c z d => exact ⟨_, _, ⟨n, e, is'⟩, ⟨_, a, b⟩, ⟨_, c, z, d⟩⟩
  | _ => simp_all

theorem get_code (good : Good P m) (i kind : BitVec 32) :
    (m.Get i kind).ifReturns fun n => ∃ c, m._code[i.toNat]? = some n ∧ n.Kind = kind ∧ IsCode m._values._nodes m._code n c := by
  simp only [Compiled.Diesis.Largo.Machine.Get]
  split
  case isFalse => trivial
  rename_i inside
  simp only [Outcome.bind_ifReturns, fits_iff, Outcome.value_ifReturns, decide_eq_true_eq]
  intro k
  obtain ⟨c, n, e, is⟩ := good.codes i inside
  have := getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Third := 0#32 }
  rw [this] at e
  exact ⟨c, this, k, Option.some.inj e ▸ is⟩

/-! What a node of each kind stands for. -/

theorem is_quote {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 1#32) : ∃ v, c = .quote v ∧ At N n.First v := by
  cases is with | quote _ a => exact ⟨_, rfl, a⟩ | _ => simp_all
theorem is_con {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 2#32) :
    ∃ cs, c = .con n.First.toNat cs ∧ CodeAt N C n.Second (.con 0 cs) := by
  cases is with | con _ a b => exact ⟨_, rfl, _, a, b⟩ | _ => simp_all
theorem is_case {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 3#32) :
    ∃ d cs, c = .case d cs ∧ CodeAt N C n.First d ∧ CodeAt N C n.Second (.con 0 cs) := by
  cases is with | case _ a b a' b' => exact ⟨_, _, rfl, ⟨_, a, b⟩, _, a', b'⟩ | _ => simp_all
theorem is_natCase {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 4#32) :
    ∃ d z s, c = .natCase d z s ∧ CodeAt N C n.First d ∧ CodeAt N C n.Second z ∧ CodeAt N C n.Third s := by
  cases is with | natCase _ a b a' b' a'' b'' => exact ⟨_, _, _, rfl, ⟨_, a, b⟩, ⟨_, a', b'⟩, _, a'', b''⟩ | _ => simp_all
theorem is_lete {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 5#32) :
    ∃ d b, c = .lete d b ∧ CodeAt N C n.First d ∧ CodeAt N C n.Second b := by
  cases is with | lete _ a b a' b' => exact ⟨_, _, rfl, ⟨_, a, b⟩, _, a', b'⟩ | _ => simp_all
theorem is_call {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 6#32) :
    ∃ cs, c = .call n.First.toNat cs ∧ CodeAt N C n.Second (.con 0 cs) := by
  cases is with | call _ a b => exact ⟨_, rfl, _, a, b⟩ | _ => simp_all
theorem is_prim {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 7#32) {p : Prim} (h : primAt n.First.toNat = some p) :
    ∃ cs, c = .prim p cs ∧ CodeAt N C n.Second (.con 0 cs) := by
  cases is with | prim _ a b h' => rw [h] at h'; cases h'; exact ⟨_, rfl, _, a, b⟩ | _ => simp_all
theorem is_listed {N : Array ValueNode} {C : Array CodeNode} {n : CodeNode} {c : Code} (is : IsCode N C n c) (k : n.Kind = 9#32) :
    ∃ d cs, c = .con 0 (d :: cs) ∧ CodeAt N C n.First d ∧ CodeAt N C n.Second (.con 0 cs) := by
  cases is with | listed _ a b a' b' => exact ⟨_, _, rfl, ⟨_, a, b⟩, _, a', b'⟩ | _ => simp_all

/-- The fact with this number. -/
theorem get_fact (good : Good P m) {i : BitVec 32} (h : i.toNat < m._facts.size) (d : Evaluation) : FactOk P m._values._nodes m._code (m._facts.getD i.toNat d) :=
  good.facts _ _ (getElem?_of_getD h d)
end Machine
