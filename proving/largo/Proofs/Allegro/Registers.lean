-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Together
import Allegro.Numbers
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! Names, and pairs of a value and a term that say the same. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit nameNumber ask after)
variable {E : Env} {j : M} {nm : W → Name}

def pushName (j : M) (v : W) : Outcome (W × M) := pushed j._names 0#32 v j._nameCount fun a => (j._nameCount, { j with _names := a, _nameCount := j._nameCount + 1#32 })
theorem addName_is (j : M) (v : W) : j.AddName v = (j._largo.Take v).bind fun i => (j._largo.NameNumber i).bind fun r => pushName { j with _largo := r.2 } v := by
  unfold Compiled.Diesis.Rules.Rules.AddName pushName pushed
  rfl
theorem pushPair_is (j : M) (value term : W) : j.PushPair value term = pushed j._pairs noPair ⟨value, term⟩ j._pairCount fun a => (j._pairCount, { j with _pairs := a, _pairCount := j._pairCount + 1#32 }) := by
  unfold Compiled.Diesis.Rules.Rules.PushPair pushed Compiled.Diesis.Rules.Pair.new
  rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem next_count {c : W} (h : c.toNat < 2 ^ 31) : (c + 1#32).toNat = c.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega

/-! ### Names -/

theorem pushName_joined (h : Joined E j) (v : W) (n : Name) (hn : At (V j) v (enc n)) : (pushName j v).ifReturns fun r => Joined E r.2 := by
  unfold pushName
  refine push_is _ _ _ _ _ h.roomNames h.sizeNames _ fun b small room same => ?_
  have some := h.someNames
  have rn := h.roomNames
  have sn := h.sizeNames
  have more := next_count (c := j._nameCount) (by omega)
  have get : ∀ k : W, k.toNat < j._nameCount.toNat → (b.setIfInBounds j._nameCount.toNat v).getD k.toNat 0#32 = j._names.getD k.toNat 0#32 := fun k l => by
    rw [getD_set _ _ _ _ _ room, ite_eq_right (by omega), same _ l]
  have back : ∀ nm, Agrees { j with _names := b.setIfInBounds j._nameCount.toNat v, _nameCount := j._nameCount + 1#32 } nm → Agrees j nm := fun nm a k z l => by
    have := a k z (by simp only [more]; omega)
    simp only [get k l] at this; exact this
  refine ⟨h.largo, h.environment, h.run, by simp only [more]; omega, by simp only [more, Array.size_setIfInBounds]; omega, by simpa using small, fun k z l => ?_, h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, h.unread,
    fun nm a => (h.good nm (back nm a)).sameCore rfl, fun nm a => (h.goodReleased nm (back nm a)).sameCore rfl, fun nm a => h.pairs nm (back nm a), fun nm a => h.shapes nm (back nm a)⟩
  simp only [more] at l
  by_cases e : k.toNat = j._nameCount.toNat
  · simp only; rw [getD_set _ _ _ _ _ room, ite_eq_left e]; exact ⟨n, hn⟩
  · simp only; rw [get k (by omega)]; exact h.named k z (by omega)

/-- A number for a name: the interpreter has shown that the value is one. -/
theorem addName_joined (h : Joined E j) (v : W) : (j.AddName v).ifReturns fun r => Joined E r.2 := by
  rw [addName_is]
  refine after (Machine.take_is h.largo v) fun _ ⟨eq, w, tv⟩ => ?_
  subst eq
  refine after (Machine.nameNumber_is h.largo h.environment tv) fun ⟨_, k⟩ ⟨⟨good, more⟩, n, en, _⟩ => ?_
  exact pushName_joined (h.step good more) _ n (en ▸ tv.grow more.values)

theorem isName_is (h : Joined E j) (v n : W) : (j.IsName v n).ifReturns fun r => r = true → ∀ nm, Agrees j nm → At (V j) v (enc (nm n)) := by
  unfold Compiled.Diesis.Rules.Rules.IsName
  refine ask (fun k => ?_) (fun _ => nofun)
  refine ask (fun _ => ?_) (fun _ => trivial)
  intro e nm a
  have e := of_decide_eq_true e
  simp only [Bool.and_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at k
  have := range32 n; have := range32 j._nameCount
  have rn := h.roomNames; have sn := h.sizeNames
  exact e ▸ a n (by intro z; subst z; simp at k) (by omega)

/-! ### Pairs -/

theorem pairAt_is (h : Joined E j) (p : W) : j.PairAt p = .value (pair j p) := by
  simp only [Compiled.Diesis.Rules.Rules.PairAt, pair]
  split
  · rename_i l
    have := h.roomPairs
    rw [ite_eq_left (by simp only [BitVec.ult, decide_eq_true_eq] at l; omega)]; rfl
  · rfl

/-- The value of a pair is what its term is. -/
theorem Joined.value (h : Joined E j) (a : Agrees j nm) {p t : W} (z : t ≠ 0#32) (e : (pair j p).Term = t) {x : Thing} (i : Is (table j) nm t x) : At (V j) (pair j p).Value (encThing x) := by
  obtain ⟨y, i', v⟩ := h.pairs nm a p (e ▸ z)
  rw [e] at i'; cases Is.one i' i; exact v

theorem pushPair_joined (h : Joined E j) (value term : W) (ok : ∀ nm, Agrees j nm → PairOk (table j) nm (V j) ⟨value, term⟩) : (j.PushPair value term).ifReturns fun r => Joined E r.2 := by
  rw [pushPair_is]
  refine push_is _ _ _ _ _ h.roomPairs h.sizePairs _ fun b small room same => ?_
  have rp := h.roomPairs
  have sp := h.sizePairs
  have kp := h.keptPairs
  have more := next_count (c := j._pairCount) (by omega)
  refine ⟨h.largo, h.environment, h.run, h.someNames, h.roomNames, h.sizeNames, h.named, by simp only [more, Array.size_setIfInBounds]; omega, by simpa using small, by simp only [more]; omega, h.keptNodes, h.keptNumbers, fun p l => ?_, h.unread,
    fun nm a => (h.good nm a).sameCore rfl, fun nm a => (h.goodReleased nm a).sameCore rfl, fun nm a p z => ?_, h.shapes⟩
  · simp only at l ⊢
    rw [getD_set _ _ _ _ _ room, ite_eq_right (by omega), same _ (by omega)]; exact h.keptTerms p l
  · have old := h.pairs nm a p
    simp only [pair, BitVec.ult, more, decide_eq_true_eq] at z old ⊢
    split at z
    · rename_i l
      rw [ite_eq_left l]
      rw [getD_set _ _ _ _ _ room] at z ⊢
      split at z
      · rename_i e; rw [ite_eq_left e]; exact ok nm a
      · rename_i e
        rw [ite_eq_right e, same _ (by omega)]
        rw [same _ (by omega)] at z
        rw [ite_eq_left (show p.toNat < j._pairCount.toNat by omega)] at old
        exact old z
    · exact absurd rfl z

section Steps
variable {β : Type} {y z : Outcome β} {claim : β → Prop}

theorem with_pair (_ : Joined E j) (p t : W) (yes : t ≠ 0#32 → (pair j p).Term = t → j._pairs.getD p.toNat noPair = pair j p → y.ifReturns claim) (no : z.ifReturns claim) :
    ((j.IsPair p t).bind fun r => if r = true then y else z).ifReturns claim := by
  unfold Compiled.Diesis.Rules.Rules.IsPair
  split
  · rename_i q
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at q
    split
    · refine ask (fun e => ?_) (fun _ => no)
      have e := of_decide_eq_true e
      have s : j._pairs.getD p.toNat noPair = pair j p := by simp only [pair]; rw [ite_eq_left q.1]
      exact yes q.2 (s ▸ e) s
    · trivial
  · exact ask nofun fun _ => no

theorem with_answer {x : Outcome Bool} {p : Prop} (k : x.ifReturns fun r => r = true → p) (yes : p → y.ifReturns claim) (no : z.ifReturns claim) : (x.bind fun r => if r = true then y else z).ifReturns claim :=
  after k fun _ q => ask (fun e => yes (q e)) fun _ => no

theorem tree_push (h : Joined E j) {value term tag a b c : W} {v : Machine.Val} (tv : At (V j) value v) (k : Fin 4) (ok : ∀ vs, At (V j) value (.con tag.toNat vs) → Machine.Firsts (V j) k a b c vs → ∀ nm, Agrees j nm → PairOk (table j) nm (V j) ⟨value, term⟩) :
    ((j._largo.IsTree value tag (BitVec.ofNat 32 k) a b c).bind fun r => if r = true then j.PushPair value term else .value (0#32, j)).ifReturns fun r => Joined E r.2 :=
  with_answer (Machine.isTree_is h.largo tv tag a b c k) (fun ⟨vs, e, f⟩ => pushPair_joined h _ _ (ok vs (e ▸ tv) f)) h
end Steps

theorem number_nat {x : W} {k : Nat} (h : (BigInteger.ofInt64 (x.signExtend 64)).value = k) : k = x.toNat := by
  rw [BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide)] at h
  have := range32 x; omega

/-- A pair is added only for a value and a term that say the same. -/
theorem addPair_joined (h : Joined E j) (value term first second third : W) : (j.AddPair value term first second third).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.AddPair
  run g0
  refine after (Machine.take_is h.largo value) fun _ ⟨_, big, tv⟩ => ?_
  have none : (if false = true then j.PushPair value term else .value (0#32, j)).ifReturns fun r => Joined E r.2 := ask nofun fun _ => h
  have there : ∀ {p : Prop} [Decidable p] {y : Outcome (W × M)}, y.ifReturns (fun r => Joined E r.2) → (if p then y else .throws .indexOutOfRange).ifReturns fun r => Joined E r.2 := fun q => ask (fun _ => q) fun _ => trivial
  have isTerm : ∀ {k : W}, kind (node j term) = k → 1 ≤ k.toNat ∧ k.toNat ≤ 11 → ∀ nm, Agrees j nm → ∃ e, Ex (table j) nm term e := fun k l nm a => by
    obtain ⟨e, x, _⟩ := (h.good nm a).isTerm (t := term) (by rw [k]; exact l); exact ⟨e, x⟩
  have isLevel : ∀ {k : W}, kind (node j term) = k → 16 ≤ k.toNat ∧ k.toNat ≤ 20 → ∀ nm, Agrees j nm → ∃ e, Lv (table j) nm term e := fun k l nm a => by
    obtain ⟨e, x, _⟩ := (h.good nm a).isLevel (t := term) (by rw [k]; exact l); exact ⟨e, x⟩
  have of : ∀ {p : W} {x v : Machine.Val}, At (V j) p x → At (V j) p v → x = v := fun a b => a.same b
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | app _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .term _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .term _) i2)
      subst e; exact ⟨.term _, .app k i1 i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | lam _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .term _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .term _) i2)
      subst e; exact ⟨.term _, .lam k i1 i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | pi _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .term _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .term _) i2)
      subst e; exact ⟨.term _, .pi k i1 i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine with_pair h _ _ (fun z3 e3 s3 => ?_) none
    refine there (there (there (tree_push h tv 3 fun vs v ⟨x, y, w, e, ax, ay, aw⟩ nm a => ?_)))
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | letE _ i1 i2 i3 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .term _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .term _) i2); cases of (s3 ▸ aw) (h.value a z3 e3 (x := .term _) i3)
      subst e; exact ⟨.term _, .letE k i1 i2 i3, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_answer (isName_is h _ _) (fun n1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_)
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | const _ i2 =>
      cases of ax (n1 nm a); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .levels _) i2)
      subst e; exact ⟨.term _, .const k i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_answer (Machine.isTree_is h.largo tv _ _ _ _ 1) (fun ⟨vs, ev, x, e, ax⟩ => ?_) none
    refine with_answer (Machine.isNumber_is ax _) (fun ⟨n, e1, a1⟩ => ?_) none
    refine pushPair_joined h _ _ fun nm a => ?_
    cases of ax a1; cases number_nat e1
    subst e; rw [ev] at tv; exact ⟨.term _, .bvar k, tv⟩
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine there (tree_push h tv 1 fun vs v ⟨x, e, ax⟩ nm a => ?_)
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | sort _ i1 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .level _) i1)
      subst e; exact ⟨.term _, .sort k i1, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_answer (Machine.isTree_is h.largo tv _ _ _ _ 1) (fun ⟨vs, ev, y, e, ay⟩ => ?_) none
    refine with_answer (Machine.isTree_is h.largo ay _ _ _ _ 1) (fun ⟨us, ey, x, e2, ax⟩ => ?_) none
    refine after (valueOf_is g0 term) fun big ⟨_, val, _⟩ => ?_
    have val := val k
    refine with_answer (Machine.isNumber_is ax _) (fun ⟨n, e1, a1⟩ => ?_) none
    refine pushPair_joined h _ _ fun nm a => ?_
    cases of ax a1; subst e2; subst ey; subst e
    have : n = (table j).value term := by omega
    subst this; rw [ev] at tv; exact ⟨.term _, .nat k, tv⟩
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine ask (fun low => there ?_) (fun _ => none)
    simp only [Bool.and_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at low
    have r1 := range32 (node j term).First; have r2 := range32 j._nameCount
    have rn := h.roomNames; have sn := h.sizeNames
    have notZero : (node j term).First ≠ 0#32 := by intro z; rw [z] at low; simp at low
    have registered : (node j term).First.toNat < j._nameCount.toNat := by omega
    obtain ⟨_, tn⟩ := h.named _ notZero registered
    refine with_answer (Machine.isTree_is h.largo tn _ _ _ _ 2) (fun ⟨us, a1, x1, x2, e1, _, ax⟩ => ?_) none
    refine with_answer (Machine.isTree_is h.largo tv _ _ _ _ 1) (fun ⟨vs, ev, x4, e, ax4⟩ => ?_) none
    refine with_answer (Machine.isTree_is h.largo ax4 _ _ _ _ 1) (fun ⟨us', a2, x3, e2, ax'⟩ => ?_) none
    refine pushPair_joined h _ _ fun nm a => ?_
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | @text _ s _ name =>
      simp only [table_node] at name
      have is := a (node j term).First notZero registered
      rw [name] at is
      have same := of (a1 ▸ tn) is
      subst e1
      injection same with _ same
      injection same with _ same
      injection same with same _
      cases of ax' ax; subst e2; subst a2; subst e
      refine ⟨.term _, .text k name, ?_⟩
      rw [ev, same] at tv; exact tv
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_answer (isName_is h _ _) (fun n1 => ?_) none
    refine with_pair h _ _ (fun z3 e3 s3 => ?_) none
    refine there (with_answer (Machine.isTree_is h.largo tv _ _ _ _ 3) (fun ⟨vs, ev, x, y, w, e, ax, ay, aw⟩ => ?_) none)
    refine with_answer (Machine.isNumber_is ay _) (fun ⟨n, e2, a2⟩ => ?_) none
    refine pushPair_joined h _ _ fun nm a => ?_
    obtain ⟨_, i⟩ := isTerm k (by decide) nm a
    cases i with
    | proj _ i3 =>
      cases of ax (n1 nm a); cases of ay a2; cases number_nat e2; cases of (s3 ▸ aw) (h.value a z3 e3 (x := .term _) i3)
      subst e; rw [ev] at tv; exact ⟨.term _, .proj k i3, tv⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine tree_push h tv 0 fun vs v e nm a => ?_
    cases (show vs = [] from e); exact ⟨.level _, .zero k, v⟩
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine there (tree_push h tv 1 fun vs v ⟨x, e, ax⟩ nm a => ?_)
    obtain ⟨_, i⟩ := isLevel k (by decide) nm a
    cases i with
    | succ _ i1 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .level _) i1)
      subst e; exact ⟨.level _, .succ k i1, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i⟩ := isLevel k (by decide) nm a
    cases i with
    | max _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .level _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .level _) i2)
      subst e; exact ⟨.level _, .max k i1 i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i⟩ := isLevel k (by decide) nm a
    cases i with
    | imax _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .level _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .level _) i2)
      subst e; exact ⟨.level _, .imax k i1 i2, v⟩
    | _ => simp_all
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine with_answer (isName_is h _ _) (fun n1 => ?_) none
    refine tree_push h tv 1 fun vs v ⟨x, e, ax⟩ nm a => ?_
    cases of ax (n1 nm a); subst e; exact ⟨.level _, .param k, v⟩
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine tree_push h tv 0 fun vs v e nm a => ?_
    cases (show vs = [] from e); exact ⟨.levels _, .nil k, v⟩
  refine ask (fun k => ?_) (fun _ => h)
  · refine with_pair h _ _ (fun z1 e1 s1 => ?_) none
    refine with_pair h _ _ (fun z2 e2 s2 => ?_) none
    refine there (there (tree_push h tv 2 fun vs v ⟨x, y, e, ax, ay⟩ nm a => ?_))
    obtain ⟨_, i, _⟩ := (h.good nm a).isLevels (t := term) (.inr k)
    cases i with
    | cons _ i1 i2 =>
      cases of (s1 ▸ ax) (h.value a z1 e1 (x := .level _) i1); cases of (s2 ▸ ay) (h.value a z2 e2 (x := .levels _) i2)
      subst e; exact ⟨.levels _, .cons k i1 i2, v⟩
    | nil => simp_all
end Allegro
