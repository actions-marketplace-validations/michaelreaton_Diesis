-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Operations
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
The constructor reads a program from numbers. `run` says which one, and the machine has that one.
-/

namespace Machine

/-- What has been read: the two stacks, the last one first, and the functions. -/
structure Loaded where
  codes : List Code
  values : List Val
  functions : List Code

/-- One step. -/
def step (s : Loaded) (kind n : Nat) : Option Loaded :=
  if kind = 0 then some { s with codes := .var n :: s.codes }
  else if kind = 1 then match s.values with | v :: vs => some { s with codes := .quote v :: s.codes, values := vs } | _ => none
  else if kind = 2 then match s.codes with | .con _ cs :: r => some { s with codes := .con n cs :: r } | _ => none
  else if kind = 3 then match s.codes with | .con _ cs :: c :: r => some { s with codes := .case c cs :: r } | _ => none
  else if kind = 4 then match s.codes with | d :: z :: c :: r => some { s with codes := .natCase c z d :: r } | _ => none
  else if kind = 5 then match s.codes with | b :: c :: r => some { s with codes := .lete c b :: r } | _ => none
  else if kind = 6 then match s.codes with | .con _ cs :: r => some { s with codes := .call n cs :: r } | _ => none
  else if kind = 7 then match s.codes with | .con _ cs :: r => some { s with codes := (match primAt n with | some p => .prim p cs | none => .stuck) :: r } | _ => none
  else if kind = 8 then some { s with codes := .con 0 [] :: s.codes }
  else if kind = 9 then match s.codes with | .con _ cs :: c :: r => some { s with codes := .con 0 (c :: cs) :: r } | _ => none
  else if kind = 10 then some { s with codes := .stuck :: s.codes }
  else if kind = 11 then some { s with values := .num n :: s.values }
  else if kind = 12 then match s.values with | .num k :: vs => some { s with values := .num (k * 1073741824 + n) :: vs } | _ => none
  else if kind = 13 then match s.values with | .con _ us :: vs => some { s with values := .con n us :: vs } | _ => none
  else if kind = 14 then some { s with values := .con 0 [] :: s.values }
  else if kind = 15 then match s.values with | .con _ us :: v :: vs => some { s with values := .con 0 (v :: us) :: vs } | _ => none
  else if kind = 16 then match s.codes with | c :: r => some { s with codes := r, functions := s.functions ++ [c] } | _ => none
  else none

/-- All steps, two numbers for each. -/
def run : List Nat → Loaded → Option Loaded
  | kind :: n :: rest, s => (step s kind n).bind (run rest)
  | _, s => some s

variable {P : List Code} {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Stacks -/

/-- The array holds this stack, the last one first here. -/
def Stack {α : Type} (R : BitVec 32 → α → Prop) (a : Array (BitVec 32)) : List α → Prop
  | [] => True
  | c :: cs => (∃ x, a[cs.length]? = some x ∧ R x c) ∧ Stack R a cs

theorem Stack.imp {α : Type} {R S : BitVec 32 → α → Prop} (h : ∀ x c, R x c → S x c) {a : Array (BitVec 32)} : ∀ {cs : List α}, Stack R a cs → Stack S a cs
  | [], _ => trivial
  | _ :: _, ⟨⟨x, e, r⟩, t⟩ => ⟨⟨x, e, h _ _ r⟩, t.imp h⟩

theorem Stack.set {α : Type} {R : BitVec 32 → α → Prop} {a : Array (BitVec 32)} {i : Nat} (y : BitVec 32) : ∀ {cs : List α}, Stack R a cs → cs.length ≤ i → Stack R (a.setIfInBounds i y) cs
  | [], _, _ => trivial
  | _ :: cs, ⟨⟨x, e, r⟩, t⟩, h => ⟨⟨x, by
      simp only [List.length_cons] at h
      rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact e, r⟩, t.set y (by simp only [List.length_cons] at h; omega)⟩

/-- One more on the stack. -/
theorem Stack.push {α : Type} {R : BitVec 32 → α → Prop} {a : Array (BitVec 32)} {i : Nat} {cs : List α} (s : Stack R a cs) (e : i = cs.length) (inside : i < a.size) {y : BitVec 32} {c : α} (r : R y c) :
    Stack R (a.setIfInBounds i y) (c :: cs) := by
  subst e
  exact ⟨⟨y, by simp [inside], r⟩, s.set y (Nat.le_refl _)⟩

/-- The last one of the stack. An empty one has none, since the place before the first one is far outside. -/
theorem Stack.pop {α : Type} {R : BitVec 32 → α → Prop} {a : Array (BitVec 32)} {top : BitVec 32} {cs : List α} (s : Stack R a cs) (size : a.size = 4096) (e : top.toNat = cs.length)
    (inside : (top - 1#32).toNat < a.size) : ∃ c r, cs = c :: r ∧ (top - 1#32).toNat = r.length ∧ R (a.getD (top - 1#32).toNat 0#32) c ∧ Stack R a r := by
  have small := top.isLt
  cases cs with
  | nil => rw [BitVec.toNat_sub] at inside; simp only [List.length_nil] at e; simp [e] at inside; omega
  | cons c r =>
    simp only [List.length_cons] at e
    have last : (top - 1#32).toNat = r.length := by rw [BitVec.toNat_sub]; simp; omega
    obtain ⟨⟨x, h, hr⟩, t⟩ := s
    refine ⟨c, r, rfl, last, ?_, t⟩
    have := getElem?_of_getD inside 0#32
    rw [last, h] at this
    rw [last, ← Option.some.inj this]; exact hr

/-! ### Making a program -/

theorem addCode_gives (good : Good P m) {k a b d : BitVec 32} {c : Code} (is : IsCode m._values._nodes m._code ⟨k, a, b, d⟩ c) :
    (m.AddCode k a b d).ifReturns fun r => Good P r.2 ∧ ∃ C, r.2 = { m with _code := C } ∧ m._code.toList <+: C.toList ∧ CodeAt m._values._nodes C r.1 c := by
  simp only [Compiled.Diesis.Largo.Machine.AddCode, CodeNode.new, Outcome.value_bind, Outcome.bind_ifReturns, fits_iff, Outcome.value_ifReturns]
  intro room
  have few := good.fewCodes
  rw [slt_of (by rw [toNat_ofNat (by omega)]; omega) (by decide), toNat_ofNat (by omega)] at room
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at room
  have before : m._code.toList <+: (m._code.push ⟨k, a, b, d⟩).toList := by simp
  have same := List.prefix_refl m._values._nodes.toList
  have here : CodeAt m._values._nodes (m._code.push ⟨k, a, b, d⟩) (BitVec.ofNat 32 (m._code.size + 1) - 1#32) c := ⟨_, by rw [last_toNat room]; simp, is.more same before⟩
  rw [Array.size_push]
  refine ⟨⟨good.values, fun i hi => ?_, fun i k e => (good.functions i k e).imp fun _ g => ⟨g.1.more same before, g.2⟩, good.few,
    fun i e f => (good.facts i e f).imp fun _ ⟨c, v, h1, h2, h3⟩ => ⟨c, v, h1, h2.more same before, h3⟩, by simp; omega⟩, _, rfl, before, here⟩
  simp only [Array.size_push] at hi
  by_cases old : i.toNat < m._code.size
  · exact (good.codes i old).imp fun _ => CodeAt.more same before
  · have : i = BitVec.ofNat 32 (m._code.size + 1) - 1#32 := BitVec.eq_of_toNat_eq (by rw [last_toNat room]; omega)
    exact ⟨c, this ▸ here⟩

theorem list_is (good : Good P m) (i : BitVec 32) : (m.List i).ifReturns fun j => j = i ∧ ∃ cs, CodeAt m._values._nodes m._code i (.con 0 cs) := by
  simp only [Compiled.Diesis.Largo.Machine.List]
  split
  case isFalse => trivial
  rename_i inside
  rw [Outcome.bind_ifReturns, fits_iff]
  intro k
  simp only [Bool.or_eq_true, decide_eq_true_eq] at k
  refine ⟨rfl, ?_⟩
  obtain ⟨c, n, e, is⟩ := good.codes i inside
  have e' := getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Third := 0#32 }
  rw [e] at e'
  rw [← Option.some.inj e'] at k
  rcases k with k | k
  · exact ⟨[], n, e, .nothing k⟩
  · obtain ⟨d, cs, rfl, _, _⟩ := is_listed is k
    exact ⟨_, n, e, is⟩

/-! ### The loop -/

/-- A machine whose program is being read. -/
structure Reading (s : Loaded) (m : Mach) (codeTop : BitVec 32) (codes : Array (BitVec 32)) (valueTop : BitVec 32) (values : Array (BitVec 32)) : Prop where
  good : Good s.functions m
  facts : m._facts = #[]
  pins : m._pins = 4294967295#32
  count : m._functions.size = s.functions.length
  codeSize : codes.size = 4096
  codeTop : codeTop.toNat = s.codes.length
  codes : Stack (CodeAt m._values._nodes m._code) codes s.codes
  valueSize : values.size = 4096
  valueTop : valueTop.toNat = s.values.length
  values : Stack (At m._values._nodes) values s.values

variable {s : Loaded} {ct vt : BitVec 32} {cs vs : Array (BitVec 32)}

theorem up_toNat {top : BitVec 32} {n : Nat} (e : top.toNat = n) (small : top.toNat < 4096) : (top + 1#32).toNat = n + 1 := by
  rw [BitVec.toNat_add]; simp; omega

/-- A new program at a free place of its stack. -/
theorem Reading.addCode (r : Reading s m ct cs vt vs) {k a b d : BitVec 32} {c : Code} (is : IsCode m._values._nodes m._code ⟨k, a, b, d⟩ c)
    {place : BitVec 32} {rest : List Code} (kept : Stack (CodeAt m._values._nodes m._code) cs rest) (e : place.toNat = rest.length)
    {values' : List Val} {vt' : BitVec 32} (hv : vt'.toNat = values'.length) (vk : Stack (At m._values._nodes) vs values') :
    (m.AddCode k a b d).ifReturns fun q => ∀ top : BitVec 32, top.toNat = rest.length + 1 → place.toNat < cs.size → Reading { s with codes := c :: rest, values := values' } q.2 top (cs.setIfInBounds place.toNat q.1) vt' vs := by
  refine Outcome.ifReturns_mono (addCode_gives r.good is) fun ⟨i, m'⟩ ⟨good, C, eq, before, here⟩ top ht inside => ?_
  subst eq
  exact ⟨good, r.facts, r.pins, r.count, by simp [r.codeSize], by simp [ht], (kept.imp fun _ _ h => h.more (List.prefix_refl _) before).push e inside here, r.valueSize, hv, vk⟩

/-- A new value at a free place of its stack. -/
theorem Reading.addValue (r : Reading s m ct cs vt vs) {i : BitVec 32} {t : ValueTable} {v : Val} (g : GivesValue m._values (i, t) v)
    {place : BitVec 32} {rest : List Val} (kept : Stack (At m._values._nodes) vs rest) (e : place.toNat = rest.length) (inside : place.toNat < vs.size) {top : BitVec 32} (ht : top.toNat = rest.length + 1) :
    Reading { s with values := v :: rest } { m with _values := t } ct cs top (vs.setIfInBounds place.toNat i) :=
  ⟨(r.good.more g.good g.keeps).1, r.facts, r.pins, r.count, r.codeSize, r.codeTop, r.codes.imp fun _ _ h => h.more g.keeps (List.prefix_refl _), by simp [r.valueSize], by simp [ht],
    (kept.imp fun _ _ h => h.more g.keeps).push e inside g.is⟩

theorem setInside {i : Nat} {a : Array (BitVec 32)} : decide (i < a.size) = true → i < a.size := of_decide_eq_true

/-- A new function. -/
theorem Reading.addFunction (r : Reading s m ct cs vt vs) {i : BitVec 32} {c : Code} {rest : List Code} (is : CodeAt m._values._nodes m._code i c)
    (kept : Stack (CodeAt m._values._nodes m._code) cs rest) {top : BitVec 32} (e : top.toNat = rest.length) :
    Reading { s with codes := rest, functions := s.functions ++ [c] } { m with _functions := m._functions.push i } top cs vt vs := by
  refine ⟨⟨r.good.values, r.good.codes, fun j k h => ?_, r.good.few, fun j k h => ?_, r.good.fewCodes⟩, r.facts, r.pins, by simp [r.count], r.codeSize, e, kept, r.valueSize, r.valueTop, r.values⟩
  · simp only [Array.getElem?_push] at h
    split at h
    · rename_i last
      cases h
      exact ⟨c, is, by rw [last, r.count]; simp⟩
    · obtain ⟨c', h1, h2⟩ := r.good.functions j k h
      exact ⟨c', h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2⟩
  · have none := r.facts
    simp only at h
    rw [none] at h; simp at h

/-- What the machine holds at first. -/
def Env0 : Val := .con 0 [.con 0 [], .con 0 []]

/-- What the constructor makes. -/
def Made (words : Array (BitVec 32)) (m : Mach) : Prop :=
  ∃ s, run (words.toList.map BitVec.toNat) ⟨[], [], []⟩ = some s ∧ Good s.functions m ∧ m._functions.size = s.functions.length ∧ m._facts = #[] ∧ m._pins = 4294967295#32 ∧
    At m._values._nodes m._environment Env0

abbrev LoopState := BitVec 32 × Array ValueNode × Array (BitVec 32) × Array CodeNode × Array (BitVec 32) × Array Evaluation × BitVec 32 × BitVec 32 × BitVec 32 × Array (BitVec 32) × BitVec 32 × Array (BitVec 32)

/-- What is true before each round. -/
def Before (words : Array (BitVec 32)) (l : LoopState) : Prop :=
  ∃ s, Reading s ⟨⟨l.2.1, l.2.2.1⟩, l.2.2.2.1, l.2.2.2.2.1, l.2.2.2.2.2.1, l.2.2.2.2.2.2.1, l.2.2.2.2.2.2.2.1⟩ l.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.2 ∧
    l.1.toNat ≤ words.size ∧ run ((words.toList.map BitVec.toNat).drop l.1.toNat) s = run (words.toList.map BitVec.toNat) ⟨[], [], []⟩

theorem small_of_not_slt {x : BitVec 32} (h : (!x.slt 0#32) = true) : x.toNat < 2 ^ 31 := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond] at h
  simp at h; split at h <;> omega

theorem ask {α : Type} {c : Prop} [Decidable c] {x y : Outcome α} {claim : α → Prop} (h : c → x.ifReturns claim) (g : ¬c → y.ifReturns claim) : (if c then x else y).ifReturns claim := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem after {α β : Type} {x : Outcome α} {f : α → Outcome β} {claim : β → Prop} {part : α → Prop} (h : x.ifReturns part) (g : ∀ a, part a → (f a).ifReturns claim) :
    (x.bind f).ifReturns claim := by rw [Outcome.bind_ifReturns]; exact Outcome.ifReturns_mono h g

theorem run_next {w : List Nat} {i : Nat} (h : i + 1 < w.length) (s : Loaded) : run (w.drop i) s = (step s w[i] w[i + 1]).bind (run (w.drop (i + 2))) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]; rfl

/-- One step is done. -/
theorem advance {words : Array (BitVec 32)} (few : words.size < 2 ^ 31) {i : BitVec 32} (h1 : i.toNat < words.size) (h2 : (i + 1#32).toNat < words.size) {s s' : Loaded}
    (same : run ((words.toList.map BitVec.toNat).drop i.toNat) s = run (words.toList.map BitVec.toNat) ⟨[], [], []⟩)
    (st : step s (words.getD i.toNat 0#32).toNat (words.getD (i + 1#32).toNat 0#32).toNat = some s') {m' : Mach} {ct vt : BitVec 32} {cs vs : Array (BitVec 32)} (r : Reading s' m' ct cs vt vs) :
    Before words (i + 2#32, m'._values._nodes, m'._values._places, m'._code, m'._functions, m'._facts, m'._pins, m'._environment, ct, cs, vt, vs) := by
  have e1 : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have e2 : (i + 2#32).toNat = i.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨s', r, by simp only [e2]; omega, ?_⟩
  simp only [e2]
  rw [← same, run_next (i := i.toNat) (by simp; omega)]
  have g1 : (words.toList.map BitVec.toNat)[i.toNat]'(by simpa using h1) = (words.getD i.toNat 0#32).toNat := by
    have := getElem?_of_getD h1 0#32
    rw [Array.getElem?_eq_getElem h1] at this
    simp [Option.some.inj this]
  have g2 : (words.toList.map BitVec.toNat)[i.toNat + 1]'(by simpa using by omega) = (words.getD (i + 1#32).toNat 0#32).toNat := by
    have := getElem?_of_getD h2 0#32
    simp only [e1] at this ⊢
    rw [Array.getElem?_eq_getElem (by omega)] at this
    simp [Option.some.inj this]
  rw [g1, g2, st]; rfl

/-- How the end of the loop makes the machine. -/
theorem finish (good : Good P m) : ∀ {claim : Mach → Prop}, (∀ t e, Good P { m with _values := t } → At t._nodes e Env0 → claim { m with _values := t, _environment := e }) →
    (((m.Truth false).bind fun r1 => (r1.2._values.Nothing).bind fun r2 => (r2.2.Listed r1.1 r2.1).bind fun r3 => (r3.2.Listed r1.1 r3.1).bind fun r4 => (r4.2.Tree 0#32 r4.1).bind fun r5 =>
      Outcome.value (Step.done (σ := LoopState) (⟨r5.2, r1.2._code, r1.2._functions, r1.2._facts, r1.2._pins, r5.1⟩ : Mach))).ifReturns fun | .next _ => False | .done m => claim m) := by
  intro claim h
  refine after (truth_gives good false) fun ⟨i1, m1⟩ ⟨t1, e1, g1⟩ => ?_
  subst e1
  refine after (nothing_gives g1.good) fun ⟨i2, t2⟩ g2 => ?_
  refine after (listed_gives g2.good _ _) fun ⟨i3, t3⟩ ⟨v, vs, a1, a2, g3⟩ => ?_
  cases a1.same (g1.is.more g2.keeps); cases a2.at.same g2.is
  refine after (listed_gives g3.good _ _) fun ⟨i4, t4⟩ ⟨v, vs, a1, a2, g4⟩ => ?_
  cases a1.same ((g1.is.more g2.keeps).more g3.keeps); cases a2.at.same g3.is
  refine after (tree_gives g4.good _ _) fun ⟨i5, t5⟩ ⟨_, vs, a1, g5⟩ => ?_
  cases a1.at.same g4.is
  exact h t5 i5 (good.more g5.good ((((g1.keeps.trans g2.keeps).trans g3.keeps).trans g4.keeps).trans g5.keeps)).1 g5.is

theorem run_short : ∀ {w : List Nat} (_ : w.length ≤ 1) (s : Loaded), run w s = some s
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: _ :: _, h, _ => by simp at h

theorem new_round (words : Array (BitVec 32)) (few : words.size < 2 ^ 31) (i : BitVec 32) (N : Array ValueNode) (places : Array (BitVec 32)) (C : Array CodeNode) (F : Array (BitVec 32)) (facts : Array Evaluation)
    (pins env ct : BitVec 32) (cs : Array (BitVec 32)) (vt : BitVec 32) (vs : Array (BitVec 32)) (before : Before words (i, N, places, C, F, facts, pins, env, ct, cs, vt, vs)) :
    (Compiled.Diesis.Largo.Machine.new.loop1 words i N places C F facts pins env ct cs vt vs).ifReturns fun | .next l => Before words l | .done m => Made words m := by
  obtain ⟨s, r, le, same⟩ := before
  simp only at r le same
  have cz := r.codeSize
  have vz := r.valueSize
  unfold Compiled.Diesis.Largo.Machine.new.loop1
  extract_lets table machine v3 v4 next1 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  refine ask (fun _ => ?_) (fun done => ?_)
  case refine_2 =>
    have all : run (words.toList.map BitVec.toNat) ⟨[], [], []⟩ = some s := by
      rw [← same, run_short]
      simp only [List.length_drop, List.length_map, Array.length_toList]
      by_cases none : words.size = 0
      · omega
      · have : (BitVec.ofNat 32 words.size - 1#32).toNat = words.size - 1 := by rw [BitVec.toNat_sub, toNat_ofNat few]; simp; omega
        rw [slt_of (by omega) (by omega), this] at done
        simp at done; omega
    exact Outcome.ifReturns_mono (finish (claim := Made words) r.good fun t e good h => ⟨s, all, ⟨good.values, good.codes, good.functions, good.few, good.facts, good.fewCodes⟩, r.count, r.facts, r.pins, h⟩)
      fun a h => by cases a with | next => exact h.elim | done m => exact h
  refine ask (fun h1 => ?_) (fun _ => trivial)
  refine ask (fun h2 => ?_) (fun _ => trivial)
  rw [Outcome.bind_ifReturns, fits_iff]
  intro positive
  have small : v4.toNat < 2 ^ 31 := small_of_not_slt positive
  have go := @advance words few i h1 h2 s
  -- a step of this kind
  have is : ∀ k : Nat, k < 17 → v5 = BitVec.ofNat 32 k → step s (words.getD i.toNat 0#32).toNat (words.getD (i + 1#32).toNat 0#32).toNat = step s k v4.toNat := by
    intro k hk e
    rw [show (words.getD i.toNat 0#32) = v5 from rfl, e, toNat_ofNat (by omega)]
  have free : ∀ {b : Bool} {q : Outcome (Step LoopState Mach)} {claim : _ → Prop}, (b = true → q.ifReturns claim) → (if b then q else .throws .indexOutOfRange).ifReturns claim := fun h => ask h fun _ => trivial
  -- one more on a stack, if there is room
  have codeUp : ct.toNat < cs.size → v6.toNat = s.codes.length + 1 := fun h => up_toNat r.codeTop (by omega)
  have valueUp : vt.toNat < vs.size → v20.toNat = s.values.length + 1 := fun h => up_toNat r.valueTop (by omega)
  -- the last of a stack
  have code1 := fun h => r.codes.pop cz r.codeTop h
  have value1 := fun h => r.values.pop vz r.valueTop h
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (r.addCode (.var rfl) r.codes r.codeTop r.valueTop r.values) fun q hq => free fun inside => ?_
    exact go same ((is 0 (by decide) k).trans (by simp [step])) (hq v6 (codeUp (of_decide_eq_true inside)) (of_decide_eq_true inside))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h => ?_
    obtain ⟨v, rest, eq, e, hv, kept⟩ := value1 (of_decide_eq_true h)
    refine after (r.addCode (.quote rfl hv) r.codes r.codeTop e kept) fun q hq => free fun inside => ?_
    exact go same ((is 1 (by decide) k).trans (by simp [step, eq])) (hq v6 (codeUp (of_decide_eq_true inside)) (of_decide_eq_true inside))
  -- a program with a list of programs
  have one : ∀ (k : BitVec 32) (n : Nat) (c : List Code → Code) (hn : n < 17) (is5 : v5 = BitVec.ofNat 32 n) (st : ∀ t cs r, s.codes = .con t cs :: r → step s n v4.toNat = some { s with codes := c cs :: r })
      (is : ∀ (l : BitVec 32) cs, CodeAt N C l (.con 0 cs) → IsCode N C ⟨k, v4, l, 0#32⟩ (c cs)),
      (if v12 = true then (Compiled.Diesis.Largo.Machine.List machine v13).bind fun r3 => (Compiled.Diesis.Largo.Machine.AddCode machine k v4 r3 0#32).bind fun r4 =>
        next1 r4.2._values._nodes r4.2._values._places r4.2._code r4.2._functions r4.2._facts r4.2._pins r4.2._environment ct (cs.setIfInBounds v11.toNat r4.1) vt vs
        else .throws .indexOutOfRange).ifReturns fun | .next l => Before words l | .done m => Made words m := by
    intro k n c hn is5 st make
    refine free fun h => ?_
    obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 (of_decide_eq_true h)
    refine after (list_is r.good v13) fun j ⟨ej, us, hl⟩ => ?_
    subst ej
    cases hc.same hl
    refine after (r.addCode (make _ _ hl) kept e r.valueTop r.values) fun q hq => ?_
    exact go same ((is n hn is5).trans (st _ _ _ eq)) (hq ct (by rw [r.codeTop, eq]; rfl) (of_decide_eq_true h))
  refine ask (fun k => ?_) (fun _ => ?_)
  · exact one 2#32 2 (.con v4.toNat) (by decide) k (fun t cs r e => by simp [step, e]) fun l cs ⟨x, a, b⟩ => .con rfl a b
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h' => free fun h => ?_
    obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 (of_decide_eq_true h)
    obtain ⟨d', rest', eq', e', hc', kept'⟩ := kept.pop cz e (of_decide_eq_true h')
    refine after (list_is r.good v13) fun j ⟨ej, us, hl⟩ => ?_
    subst ej
    cases hc.same hl
    obtain ⟨x, a, b⟩ := hl; obtain ⟨x', a', b'⟩ := hc'
    refine after (r.addCode (.case rfl a' b' a b) kept' e' r.valueTop r.values) fun q hq => ?_
    exact go same ((is 3 (by decide) k).trans (by simp [step, eq, eq'])) (hq v11 (by rw [e, eq']; rfl) (of_decide_eq_true h'))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine ask (fun h3 => ?_) (fun _ => trivial)
    refine ask (fun h2' => ?_) (fun _ => trivial)
    refine ask (fun h1' => ?_) (fun _ => trivial)
    have e19 : v19 = ct - 1#32 := by show ct - 2#32 + 1#32 = ct - 1#32; bv_omega
    have e17 : v17 = v19 - 1#32 := by show ct - 2#32 = ct - 2#32 + 1#32 - 1#32; bv_omega
    rw [e19] at h1'
    obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 h1'
    rw [e17, e19] at h2'
    obtain ⟨d', rest', eq', e', hc', kept'⟩ := kept.pop cz e h2'
    rw [← e19, ← e17] at e' hc'
    obtain ⟨d'', rest'', eq'', e'', hc'', kept''⟩ := kept'.pop cz e' h3
    rw [← e19] at hc
    obtain ⟨x, a, b⟩ := hc; obtain ⟨x', a', b'⟩ := hc'; obtain ⟨x'', a'', b''⟩ := hc''
    refine after (r.addCode (.natCase rfl a'' b'' a' b' a b) kept'' e'' r.valueTop r.values) fun q hq => ?_
    exact go same ((is 4 (by decide) k).trans (by simp [step, eq, eq', eq''])) (hq v17 (by rw [e', eq'']; rfl) h3)
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h' => free fun h => ?_
    obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 (of_decide_eq_true h)
    obtain ⟨d', rest', eq', e', hc', kept'⟩ := kept.pop cz e (of_decide_eq_true h')
    obtain ⟨x, a, b⟩ := hc; obtain ⟨x', a', b'⟩ := hc'
    refine after (r.addCode (.lete rfl a' b' a b) kept' e' r.valueTop r.values) fun q hq => ?_
    exact go same ((is 5 (by decide) k).trans (by simp [step, eq, eq'])) (hq v11 (by rw [e, eq']; rfl) (of_decide_eq_true h'))
  refine ask (fun k => ?_) (fun _ => ?_)
  · exact one 6#32 6 (.call v4.toNat) (by decide) k (fun t cs r e => by simp [step, e]) fun l cs ⟨x, a, b⟩ => .call rfl a b
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine one 7#32 7 (fun cs => match primAt v4.toNat with | some p => .prim p cs | none => .stuck) (by decide) k (fun t cs r e => by simp [step, e]) fun l cs ⟨x, a, b⟩ => ?_
    cases h : primAt v4.toNat with
    | none => exact .noPrim rfl a b h
    | some p => exact .prim rfl a b h
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (r.addCode (.nothing rfl) r.codes r.codeTop r.valueTop r.values) fun q hq => free fun inside => ?_
    exact go same ((is 8 (by decide) k).trans (by simp [step])) (hq v6 (codeUp (of_decide_eq_true inside)) (of_decide_eq_true inside))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h' => free fun h => ?_
    obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 (of_decide_eq_true h)
    obtain ⟨d', rest', eq', e', hc', kept'⟩ := kept.pop cz e (of_decide_eq_true h')
    refine after (list_is r.good v13) fun j ⟨ej, us, hl⟩ => ?_
    subst ej
    cases hc.same hl
    obtain ⟨x, a, b⟩ := hl; obtain ⟨x', a', b'⟩ := hc'
    refine after (r.addCode (.listed rfl a' b' a b) kept' e' r.valueTop r.values) fun q hq => ?_
    exact go same ((is 9 (by decide) k).trans (by simp [step, eq, eq'])) (hq v11 (by rw [e, eq']; rfl) (of_decide_eq_true h'))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (r.addCode (.never rfl) r.codes r.codeTop r.valueTop r.values) fun q hq => free fun inside => ?_
    exact go same ((is 10 (by decide) k).trans (by simp [step])) (hq v6 (codeUp (of_decide_eq_true inside)) (of_decide_eq_true inside))
  have number : v21.value = (v4.toNat : Int) := by
    show (BigInteger.ofInt64 (v4.signExtend 64)).value = _
    rw [BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega)]
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (number_gives r.good.values v21) fun q ⟨n, en, g⟩ => free fun inside => ?_
    have : n = v4.toNat := by omega
    subst this
    exact go same ((is 11 (by decide) k).trans (by simp [step])) (r.addValue g r.values r.valueTop (of_decide_eq_true inside) (valueUp (of_decide_eq_true inside)))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h => ?_
    obtain ⟨v, rest, eq, e, hv, kept⟩ := value1 (of_decide_eq_true h)
    refine after (get_number r.good v10) fun x ⟨a, ea, ha⟩ => ?_
    cases hv.same ha
    refine after (part := fun y => y.value = x.Number.value * (BigInteger.of 1073741824).value) (BigInteger.checked_ifReturns fun y hy => hy) fun y hy => ?_
    refine after (part := fun z => z.value = y.value + v21.value) (BigInteger.checked_ifReturns fun z hz => hz) fun z hz => ?_
    refine after (number_gives r.good.values z) fun q ⟨n, en, g⟩ => ?_
    have : n = a * 1073741824 + v4.toNat := by
      rw [show (BigInteger.of 1073741824).value = 1073741824 from by decide, ea] at hy
      omega
    subst this
    exact go same ((is 12 (by decide) k).trans (by simp [step, eq])) (r.addValue g kept e (of_decide_eq_true h) (by rw [r.valueTop, eq]; rfl))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine free fun h => ?_
    obtain ⟨v, rest, eq, e, hv, kept⟩ := value1 (of_decide_eq_true h)
    refine after (tree_gives r.good.values v4 v10) fun q ⟨_, us, a, g⟩ => ?_
    cases hv.same a.at
    exact go same ((is 13 (by decide) k).trans (by simp [step, eq])) (r.addValue g kept e (of_decide_eq_true h) (by rw [r.valueTop, eq]; rfl))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (nothing_gives r.good.values) fun q g => free fun inside => ?_
    exact go same ((is 14 (by decide) k).trans (by simp [step])) (r.addValue g r.values r.valueTop (of_decide_eq_true inside) (valueUp (of_decide_eq_true inside)))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine ask (fun h' => ?_) (fun _ => trivial)
    refine free fun h => ?_
    obtain ⟨v, rest, eq, e, hv, kept⟩ := value1 (of_decide_eq_true h)
    obtain ⟨v', rest', eq', e', hv', kept'⟩ := kept.pop vz e h'
    refine after (listed_gives r.good.values _ v10) fun q ⟨u, us, a1, a2, g⟩ => ?_
    cases hv'.same a1; cases hv.same a2.at
    exact go same ((is 15 (by decide) k).trans (by simp [step, eq, eq'])) (r.addValue g kept' e' h' (by rw [e, eq']; rfl))
  rw [Outcome.bind_ifReturns, fits_iff]
  intro k
  have k : v5 = 16#32 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at k; exact k.1
  refine free fun h => ?_
  obtain ⟨d, rest, eq, e, hc, kept⟩ := code1 (of_decide_eq_true h)
  exact go same ((is 16 (by decide) k).trans (by simp [step, eq])) (r.addFunction hc kept e)

/-- The constructor reads this program and no other. -/
theorem new_made (words : Array (BitVec 32)) (few : words.size < 2 ^ 31) : (Compiled.Diesis.Largo.Machine.new words).ifReturns (Made words) := by
  unfold Compiled.Diesis.Largo.Machine.new
  refine after new_good fun t ⟨good, _⟩ => ?_
  extract_lets empty
  refine loop_ifReturns (Before words) ⟨⟨[], [], []⟩, ?_, Nat.zero_le _, rfl⟩ fun l before => Outcome.ifReturns_mono (new_round words few _ _ _ _ _ _ _ _ _ _ _ _ before) fun a h => by cases a <;> exact h
  exact ⟨⟨good, fun i h => by simp at h, fun i k h => by simp at h, by simp, fun i e h => by simp at h, by simp⟩, rfl, rfl, rfl, by simp [empty], rfl, trivial, by simp [empty], rfl, trivial⟩
end Machine
