-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Knowing
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! Special names, what is kept, and what is left when the facts are dropped because more has been declared. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit nameNumber ask after)
variable {E E' : Env} {j : M} {nm : W → Name} {m : M} {D D' : Declares} {env env' : Env}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Special names -/

/-- The six names of a machine, and that nothing else is different. -/
def renamed (m : M) (a b c d e f : W) : M := { m with _numberType := a, _zeroName := b, _successorName := c, _true := d, _false := e, _textType := f }

theorem Good.renamed (g : Good nm D env m) {a b c d e f : W} (ha : a ≠ 0#32 → nm a = natName ∧ natLitStored env = true) (hb : b ≠ 0#32 → nm b = natZeroName ∧ natLitStored env = true) (hc : c ≠ 0#32 → nm c = natSuccName ∧ natLitStored env = true)
    (hd : d ≠ 0#32 → nm d = boolTrueName) (he : e ≠ 0#32 → nm e = boolFalseName) (hf : f ≠ 0#32 → nm f = stringName ∧ strLitStored env = true ∧ strTableOk env = true) : Good nm D env (renamed m a b c d e f) :=
  ⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, g.someFacts, g.roomFacts, g.sizeFacts, g.facts, g.firstFact, g.someRows, g.roomRows, g.sizeRows, g.firstRow,
    by have T : table (Allegro.renamed m a b c d e f) = table m := rfl
       rw [T]; refine g.rows.grow (.refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl,
    by have T : table (Allegro.renamed m a b c d e f) = table m := rfl
       rw [T]; refine g.constants.grow (.refl _) ?_; rfl, ⟨ha, hb, hc, hd, he, g.names.operation, hf⟩⟩

theorem useName_joined (h : Joined E j) (name : W) : (j.UseName name).ifReturns fun r => Joined E r := by
  unfold Compiled.Diesis.Rules.Rules.UseName
  refine ask (fun p => ?_) (fun _ => h)
  refine ask (fun _ => ?_) (fun _ => trivial)
  simp only [Bool.and_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at p
  have r1 := range32 name; have r2 := range32 j._nameCount
  have rn := h.roomNames; have sn := h.sizeNames
  have nz : name ≠ 0#32 := by intro z; subst z; simp at p
  have low : name.toNat < j._nameCount.toNat := by omega
  obtain ⟨n0, at0⟩ := h.named name nz low
  refine after (Machine.nameNumber_is h.largo h.environment at0) fun ⟨r, k⟩ ⟨⟨good, more⟩, n, en, num⟩ => ?_
  have h' := h.step good more
  have means : ∀ nm, Agrees { j with _largo := k } nm → nm name = n := fun nm a =>
    Machine.enc_inj.mp (((h.agreesBack more.values a) name nz low).same (en ▸ at0))
  replace num : r.toNat = nameNumber E n := num
  clear at0 en r1 r2 rn sn low
  extract_lets v1 v2 v3 v4 v5
  have finish : ∀ {a b c d e f : W}, (∀ nm, Agrees { j with _largo := k } nm → ∀ m : M, Good nm (declares E nm) E m → m._numberType = j._numberType → m._zeroName = j._zeroName → m._successorName = j._successorName → m._true = j._true → m._false = j._false → m._textType = j._textType →
      Good nm (declares E nm) E (renamed m a b c d e f)) → Joined E (renamed { j with _largo := k } a b c d e f) := fun ok =>
    ⟨h'.largo, h'.environment, h'.run, h'.someNames, h'.roomNames, h'.sizeNames, h'.named, h'.roomPairs, h'.sizePairs, h'.keptPairs, h'.keptNodes, h'.keptNumbers, h'.keptTerms, h'.unread,
      fun nm a => ok nm a _ (h'.good nm a) rfl rfl rfl rfl rfl rfl, fun nm a => ok nm a _ (h'.goodReleased nm a) rfl rfl rfl rfl rfl rfl, h'.pairs, h'.shapes⟩
  by_cases high : 14 < r.toNat
  · rcases special_name num high with ⟨rfl, e, l⟩ | ⟨rfl, e, l⟩ | ⟨rfl, e, l⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e, l⟩
    all_goals
      refine finish (fun nm a m g e1 e2 e3 e4 e5 e6 => g.renamed ?_ ?_ ?_ ?_ ?_ ?_)
      all_goals
        simp only [v1, v2, v3, v4, v5, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
        first
          | exact g.names.type
          | exact g.names.zero
          | exact g.names.successor
          | exact g.names.isTrue
          | exact g.names.isFalse
          | exact g.names.text
          | exact fun _ => ⟨(means nm a).trans e, l⟩
          | exact fun _ => (means nm a).trans e
  · have no : ∀ i : Nat, 14 < i → i < 2 ^ 32 → ¬r = BitVec.ofNat 32 i := fun i l l' q => high (by rw [q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l']; exact l)
    have n1 := no 15 (by decide) (by decide); have n2 := no 16 (by decide) (by decide); have n3 := no 17 (by decide) (by decide); have n4 := no 18 (by decide) (by decide); have n5 := no 19 (by decide) (by decide); have n6 := no 20 (by decide) (by decide)
    simp only [v1, v2, v3, v4, v5, decide_eq_true_eq, n1, n2, n3, n4, n5, n6, ite_false]
    exact h'

/-! ### What stays -/

/-- Without facts and lines, in an environment that has more. -/
theorem dropped_good (g : Good nm D env m) (more : ∀ n c, env.find? n = some c → env'.find? n = some c) (moreTables : ∀ n t, env.findTable? n = some t → env'.findTable? n = some t) (same : ∀ c, (constant m c).Kind ≠ 0#32 → D'.parameters c = D.parameters c) :
    Good nm D' env' { m with _factCount := 1#32, _session := 0#32, _rowCount := 1#32 } := by
  have lit : natLitStored env = true → natLitStored env' = true := fun l => by
    simp only [natLitStored, Bool.and_eq_true, Option.isSome_iff_exists] at l ⊢
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨c, hc⟩⟩ := l
    exact ⟨⟨⟨a, more _ _ ha⟩, ⟨b, more _ _ hb⟩⟩, ⟨c, more _ _ hc⟩⟩
  have text : strLitStored env = true ∧ strTableOk env = true → strLitStored env' = true ∧ strTableOk env' = true := fun ⟨l, t⟩ => by
    refine ⟨strLitStored_of_find (fun n h => by obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h; rw [more _ _ hc]; rfl) l, ?_⟩
    unfold strTableOk Env.findProj? at t ⊢
    cases q : env.findTable? stringName with
    | none => rw [q] at t; exact absurd t (by decide)
    | some x => rw [q] at t; rw [moreTables _ _ q]; exact t
  have first : ∀ f : W, Allegro.fact { m with _factCount := 1#32, _session := 0#32, _rowCount := 1#32 } f = if f = 0#32 then Allegro.fact m 0#32 else noFact := fun f => by
    have := g.someFacts
    rw [fact_if]
    by_cases z : f = 0#32
    · subst z; rw [ite_eq_left (show (0#32).toNat < (1#32).toNat by decide), ite_eq_left rfl, fact_if, ite_eq_left (show (0#32).toNat < _ from this)]
    · rw [ite_eq_right z]; exact ite_eq_right fun q => not_zero z (Nat.lt_one_iff.mp q)
  refine ⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, Nat.le_refl 1, Nat.le_trans g.someFacts g.roomFacts, g.sizeFacts, fun f k => ?_, by rw [first, ite_eq_left rfl]; exact g.firstFact,
    Nat.le_refl 1, Nat.le_trans g.someRows g.roomRows, g.sizeRows, g.firstRow, .none (show 0#32 ≠ 1#32 by decide) (show 0#32 ≠ 2#32 by decide), ⟨g.constants.size, fun c k => ?_, fun c k => ?_, fun c k => ?_, fun c k => ?_⟩,
    ⟨fun k => (g.names.type k).imp id lit, fun k => (g.names.zero k).imp id lit, fun k => (g.names.successor k).imp id lit, g.names.isTrue, g.names.isFalse, g.names.operation, fun k => (g.names.text k).imp id text⟩⟩
  · rw [first] at k
    split at k
    · exact absurd g.firstFact k
    · exact absurd rfl k
  · rw [same c k]; exact g.constants.parameters c k
  · rw [same c k]
    obtain ⟨ci, ty, a, b⟩ := g.constants.type c k
    exact ⟨ci, ty, more _ _ a, b⟩
  · rw [same c k]; exact g.constants.distinct c k
  · obtain ⟨cv, v, w, a, b⟩ := g.constants.value c k
    exact ⟨cv, v, w, more _ _ a, b⟩

theorem keep_joined (h : Joined E j) : j.Keep.ifReturns fun r => Joined E r := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  refine ⟨h.largo, h.environment, h.run, h.someNames, h.roomNames, h.sizeNames, h.named, h.roomPairs, h.sizePairs, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun p l => ?_, h.unread, fun nm a => (h.good nm a).sameCore rfl,
    fun nm a => (dropped_good (h.good nm a) (fun _ _ => id) (fun _ _ => id) (fun _ _ => rfl)).sameCore rfl, h.pairs, h.shapes⟩
  have e : j._pairs.getD p.toNat noPair = pair j p := by rw [pair_if, ite_eq_left (show p.toNat < j._pairCount.toNat from l)]
  show (j._pairs.getD p.toNat noPair).Term.toNat < j._nodeCount.toNat
  rw [e]
  by_cases z : (pair j p).Term = 0#32
  · rw [z]; exact g0.some
  · obtain ⟨x, i, _⟩ := h.pairs nm0 a0 p z
    have k : kind (node j (pair j p).Term) ≠ 0#32 := Is.kind i
    rw [node_if] at k
    split at k
    · assumption
    · exact absurd rfl k

/-- The environment has more now, and the interpreter holds it. Then no fact stays, and the terms and pairs that were kept do. -/
theorem release_joined (h : Joined E j) {k : Compiled.Diesis.Largo.Machine} (good : Machine.Good k) (grow : Loop.Grows j._largo._runner._trees k._runner._trees) (environment : At k._runner._trees k._environment (enc E'))
    (run : ∃ pins ds, MixedRun limit pins ds E' ∧ (k._pins ≠ 0#32 → At k._runner._trees k._pins (enc pins)) ∧ (k._pins = 0#32 → ds = [])) (more : Extends E E') (moreTables : KeepsTables E E') {u : W}
    (unread : u.slt 0#32 = true ∨ ∃ cs : List ConstantInfo, At k._runner._trees u (enc cs) ∧ cs <:+ E'.consts) : Joined E' { released { j with _largo := k } with _unread := u } := by
  have up : ∀ {i : W} {v : Machine.Val}, At (V j) i v → At k._runner._trees i v := fun a => a.grow grow
  have back : ∀ nm, Agrees { released { j with _largo := k } with _unread := u } nm → Agrees j nm := fun nm a => h.agreesBack grow (nm := nm) a
  have same : ∀ nm, Agrees j nm → ∀ c, (constant (released j) c).Kind ≠ 0#32 → (declares E' nm).parameters c = (declares E nm).parameters c := fun nm a c q => by
    obtain ⟨ci, _, found, _⟩ := (h.goodReleased nm a).constants.type c q
    simp only [declares, found, more _ _ found]
  have g : ∀ nm, Agrees j nm → Good nm (declares E' nm) E' (released j) := fun nm a => (dropped_good (h.goodReleased nm a) more moreTables (same nm a)).sameCore rfl
  have kept := h.keptPairs
  refine ⟨good, environment, run, h.someNames, h.roomNames, h.sizeNames, fun x z l => (h.named x z l).imp fun _ => up, Nat.le_trans h.keptPairs h.roomPairs, h.sizePairs, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    h.keptTerms, unread, fun nm a => (g nm (back nm a)).sameCore rfl, fun nm a => (g nm (back nm a)).sameCore rfl, fun nm a p z => ?_, fun nm a c k => ?_⟩
  rotate_left
  · obtain ⟨⟨ci, p, q⟩, r⟩ := h.shapes nm (back nm a) c k
    exact ⟨⟨ci, more _ _ p, up q⟩, fun s => (r s).imp fun _ ⟨p, q⟩ => ⟨moreTables _ _ p, up q⟩⟩
  have small_pair : pair { released { j with _largo := k } with _unread := u } p = if p.toNat < j._pairsKept.toNat then j._pairs.getD p.toNat noPair else noPair := pair_if _ _
  by_cases l : p.toNat < j._pairsKept.toNat
  · have e : pair { released { j with _largo := k } with _unread := u } p = pair j p := by
      rw [small_pair, pair_if, ite_eq_left l, ite_eq_left (by omega)]
    rw [e] at z ⊢
    obtain ⟨x, i, v⟩ := h.pairs nm (back nm a) p z
    have small := h.keptTerms p l
    have e' : j._pairs.getD p.toNat noPair = pair j p := by rw [pair_if, ite_eq_left (by omega)]
    rw [e'] at small
    exact ⟨x, Is.keep h (back nm a) i small, up v⟩
  · exact absurd (by rw [small_pair, ite_eq_right l]; rfl) z
end Allegro
