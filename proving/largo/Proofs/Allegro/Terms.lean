-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Write
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The methods that make terms, levels and lists. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M}

/-- One call after the other. -/
theorem bound {α β : Type} {x : Outcome α} {f : α → Outcome β} {p : α → Prop} {q : β → Prop} (h : x.ifReturns p) (k : ∀ a, p a → (f a).ifReturns q) : (x.bind f).ifReturns q := by
  rw [Outcome.bind_ifReturns]; exact Outcome.ifReturns_mono h k

/-! ### What a node of some kind stands for -/

theorem isTerm_is (k : W) : Compiled.Diesis.Rules.Rules.IsTerm k = .value (decide (1 ≤ k.toNat ∧ k.toNat ≤ 11)) := by
  unfold Compiled.Diesis.Rules.Rules.IsTerm
  congr 1
  have := range32 k
  rw [Bool.eq_iff_iff]
  simp only [BitVec.slt_eq_decide, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
    show (1#32).toInt = 1 from rfl, show (11#32).toInt = 11 from rfl]
  omega

theorem isLevel_is (k : W) : Compiled.Diesis.Rules.Rules.IsLevel k = .value (decide (16 ≤ k.toNat ∧ k.toNat ≤ 20)) := by
  unfold Compiled.Diesis.Rules.Rules.IsLevel
  congr 1
  have := range32 k
  rw [Bool.eq_iff_iff]
  simp only [BitVec.slt_eq_decide, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
    show (16#32).toInt = 16 from rfl, show (20#32).toInt = 20 from rfl]
  omega

theorem isAssumptions_is (k : W) : Compiled.Diesis.Rules.Rules.IsAssumptions k = .value (decide (k = 21#32 ∨ k = 23#32 ∨ k = 24#32)) := by
  unfold Compiled.Diesis.Rules.Rules.IsAssumptions
  simp only [Bool.decide_or]

/-- The larger of two numbers. -/
def larger (a b : W) : W := if a.slt b then b else a
theorem larger_is (a b : W) : Compiled.Diesis.Rules.Rules.Larger a b = .value (larger a b) := by
  unfold Compiled.Diesis.Rules.Rules.Larger larger; split <;> rfl
theorem larger_nat {a b : W} (h : a.toNat < 2 ^ 31) (g : b.toNat < 2 ^ 31) : (larger a b).toNat = max a.toNat b.toNat := by
  unfold larger; have := range32 a; have := range32 b
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq]; split <;> omega

theorem kind_small (x : N) : (kind x).toNat < 32 := by
  unfold kind; rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem marked_two (x : N) : marked x = 0#32 ∨ marked x = 32#32 := by
  unfold marked
  by_cases h : x.Info.getLsbD 5
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    by_cases e : i = 5
    · subst e; simp [h]
    · rw [show (32#32).getLsbD i = false by rw [BitVec.getLsbD, show (32#32).toNat = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp; omega, Bool.and_false]
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    by_cases e : i = 5
    · subst e; rw [Bool.eq_false_iff.2 h]; simp
    · rw [show (32#32).getLsbD i = false by rw [BitVec.getLsbD, show (32#32).toNat = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp; omega, Bool.and_false]; simp
theorem two_or {a b : W} (h : a = 0#32 ∨ a = 32#32) (g : b = 0#32 ∨ b = 32#32) : (a ||| b = 0#32 ∨ a ||| b = 32#32) ∧ (a ||| b = 0#32 → a = 0#32 ∧ b = 0#32) := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> decide

theorem Good.isTerm (g : Good nm D env m) {t : W} (h : 1 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 11) : ∃ e, Ex (table m) nm t e ∧ TermOk (node m t) e := by
  rcases g.nodes t (by intro e; rw [e] at h; simp at h) with ⟨_, _, e, o⟩ | ⟨a, _, _, _, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact ⟨_, e, o⟩
  · simp only [table_node] at a; omega
  all_goals rcases a with a | a <;> simp only [table_node] at a <;> rw [a] at h <;> simp at h

theorem Good.isLevel (g : Good nm D env m) {t : W} (h : 16 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 20) :
    ∃ l, Lv (table m) nm t l ∧ (marked (node m t) = 0#32 → Plain (.level l)) := by
  rcases g.nodes t (by intro e; rw [e] at h; simp at h) with ⟨_, a, _, _⟩ | ⟨_, _, l, p, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · simp only [table_node] at a; omega
  · exact ⟨_, l, p⟩
  all_goals rcases a with a | a <;> simp only [table_node] at a <;> rw [a] at h <;> simp at h

theorem Good.isLevels (g : Good nm D env m) {t : W} (h : kind (node m t) = 21#32 ∨ kind (node m t) = 22#32) :
    ∃ ls, Lvs (table m) nm t ls ∧ (marked (node m t) = 0#32 → Plain (.levels ls)) ∧ (node m t).Third.toNat = ls.length ∧ ls.length < 2 ^ 31 := by
  rcases g.nodes t (by rcases h with h | h <;> rw [h] <;> decide) with ⟨_, a, _, _⟩ | ⟨a, b, _⟩ | ⟨_, l, p, _, n, s⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · simp only [table_node] at a; rcases h with h | h <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a b; rcases h with h | h <;> rw [h] at a b <;> simp at a b
  · exact ⟨_, l, p, n, s⟩
  all_goals simp only [table_node] at a; rcases h with h | h <;> rcases a with a | a <;> rw [h] at a <;> simp at a

theorem Good.isValues (g : Good nm D env m) {t : W} (h : kind (node m t) = 12#32 ∨ kind (node m t) = 13#32) :
    ∃ vs, Vals (table m) nm t vs ∧ (∀ v ∈ vs, v.looseBVarsBounded 0 = true) ∧ (node m t).Third.toNat = vs.length ∧ vs.length < 2 ^ 31 ∧
      (node m t).Fresh.toNat < 2 ^ 31 ∧ (∀ d, (∀ v ∈ vs, WS d v) ↔ (node m t).Fresh.toNat ≤ d) := by
  rcases g.nodes t (by rcases h with h | h <;> rw [h] <;> decide) with ⟨_, a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _⟩ | ⟨_, l, p, n, s, q, w⟩ | ⟨a, _⟩
  · simp only [table_node] at a; rcases h with h | h <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a; rcases h with h | h <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a; rcases h with h | h <;> rcases a with a | a <;> rw [h] at a <;> simp at a
  · exact ⟨_, l, p, n, s, q, w⟩
  · simp only [table_node] at a; rcases h with h | h <;> rcases a with a | a <;> rw [h] at a <;> simp at a

theorem Good.isAssumptions (g : Good nm D env m) {t : W} (h : kind (node m t) = 21#32 ∨ kind (node m t) = 23#32 ∨ kind (node m t) = 24#32) : ∃ hs, Assumes (table m) nm t hs := by
  rcases h with h | h
  · exact ⟨[], .nil h⟩
  rcases g.nodes t (by rcases h with h | h <;> rw [h] <;> decide) with ⟨_, a, _, _⟩ | ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, a⟩
  · simp only [table_node] at a; rcases h with h | h <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a; rcases h with h | h <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a; rcases h with h | h <;> rcases a with a | a <;> rw [h] at a <;> simp at a
  · simp only [table_node] at a; rcases h with h | h <;> rcases a with a | a <;> rw [h] at a <;> simp at a
  · exact ⟨_, a⟩

/-! ### New nodes -/

theorem add0 (g : Good nm D env m) (k l p a b c f : W) (hk : k.toNat < 32) (h9 : k ≠ 9#32) (hp : p = 0#32 ∨ p = 32#32) (hl : l.toNat ≤ 2 ^ 24)
    (ok : ∀ (T : Table) (t : W), (table m).Le T → kind (T.node t) = k → marked (T.node t) = p → loose (T.node t) = l → (T.node t).First = a → (T.node t).Second = b → (T.node t).Third = c → (T.node t).Fresh = f → NodeOk T nm t) :
    (Compiled.Diesis.Rules.Rules.Add m k l p a b c f).ifReturns fun r => Kept nm D env m r.2 :=
  Outcome.ifReturns_mono (addNode g k l p a b c f hk hp hl 0 (fun h => absurd h h9) (fun _ => rfl)
    fun T t x le e _ => by subst e; exact ok T t le) fun _ h => h.1

theorem addTerm (g : Good nm D env m) (k l p a b c f : W) (e : Expr) (hk : 1 ≤ k.toNat ∧ k.toNat ≤ 11) (h9 : k ≠ 9#32) (hp : p = 0#32 ∨ p = 32#32) (small : l.toNat < 2 ^ 31)
    (ex : ∀ (T : Table) (t : W), (table m).Le T → kind (T.node t) = k → (T.node t).First = a → (T.node t).Second = b → (T.node t).Third = c → Ex T nm t e)
    (lb : ∀ n, l.toNat ≤ n → e.looseBVarsBounded n = true) (fs : f.toNat < 2 ^ 31) (fr : ∀ d, WS d e ↔ f.toNat ≤ d) (pl : p = 0#32 → Plain (.term e))
    (ar : k = 5#32 → c.toNat = e.getAppArgs.length ∧ c.toNat < 2 ^ 31) : 
    (Compiled.Diesis.Rules.Rules.Add m k l p a b c f).ifReturns fun r => Kept nm D env m r.2 := by
  by_cases hl : l.toNat ≤ 2 ^ 24
  · refine add0 g k l p a b c f (by omega) h9 hp hl fun T t le q1 q2 q3 q4 q5 q6 q7 => ?_
    refine .term (e := e) (by rw [q1]; exact hk.1) (by rw [q1]; exact hk.2) (ex T t le q1 q4 q5 q6) ⟨by rw [q3]; exact hl, by rw [q3]; exact lb, by rw [q7]; exact fs, by rw [q7]; exact fr, by rw [q2]; exact pl, by rw [q1, q6]; exact ar⟩
  · have few : (16777216#32).slt l = true := by
      have := range32 l
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl]; omega
    unfold Compiled.Diesis.Rules.Rules.Add
    rw [few]; exact Kept.refl g

/-- Runs what only reads, and leaves one goal for each way through. -/
macro "run" g:ident : tactic => `(tactic|
  simp only [($g).term, ($g).fact, ($g).constant, kind_is, loose_is, marked_is, says_is, number_is, isTerm_is, isLevel_is, isAssumptions_is, larger_is, Outcome.value_bind])

/-! What is made of parts without parameters has none. -/
section
variable {f a b : Expr} {l r : Level} {ls : List Level}
local macro "plain" : tactic => `(tactic| simp_all only [Plain, Thing.withLevels, instantiateLevelParams, Level.subst, List.map_cons, Thing.term.injEq, Thing.level.injEq, Thing.levels.injEq, implies_true])
theorem plainApp (p : Plain (.term f)) (q : Plain (.term a)) : Plain (.term (.app f a)) := by plain
theorem plainLam (p : Plain (.term f)) (q : Plain (.term a)) : Plain (.term (.lam f a)) := by plain
theorem plainPi (p : Plain (.term f)) (q : Plain (.term a)) : Plain (.term (.forallE f a)) := by plain
theorem plainLet (p : Plain (.term f)) (q : Plain (.term a)) (r : Plain (.term b)) : Plain (.term (.letE f a b)) := by plain
theorem plainFree {i} (p : Plain (.term f)) : Plain (.term (.fvar i f)) := by plain
theorem plainProj {n i} (p : Plain (.term f)) : Plain (.term (.proj n i f)) := by plain
theorem plainSort (p : Plain (.level l)) : Plain (.term (.sort l)) := by plain
theorem plainConst {n} (p : Plain (.levels ls)) : Plain (.term (.const n ls)) := by plain
theorem plainSucc (p : Plain (.level l)) : Plain (.level (.succ l)) := by plain
theorem plainMax (p : Plain (.level l)) (q : Plain (.level r)) : Plain (.level (.max l r)) := by plain
theorem plainImax (p : Plain (.level l)) (q : Plain (.level r)) : Plain (.level (.imax l r)) := by plain
theorem plainCons (p : Plain (.level l)) (q : Plain (.levels ls)) : Plain (.levels (l :: ls)) := by plain
end

theorem Ex.noArguments {T : Table} {t : W} {e : Expr} (h : Ex T nm t e) (n : kind (T.node t) ≠ 5#32) : e.getAppArgs = [] := by
  cases h <;> first | rfl | contradiction

theorem less_one (l : W) (h : l.toNat ≤ 2 ^ 24) : (larger 0#32 (l - 1#32)).toNat = l.toNat - 1 := by
  by_cases z : l = 0#32
  · subst z; rfl
  · have : 1 ≤ l.toNat := by rcases Nat.eq_zero_or_pos l.toNat with h | h; exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) z; exact h
    have s : (l - 1#32).toNat = l.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    rw [larger_nat (by simp) (by omega), s]; simp

/-- The number of variables of a binder. The body has one more. -/
theorem under_one (a l : W) (h : a.toNat ≤ 2 ^ 24) (g : l.toNat ≤ 2 ^ 24) : (larger a (l - 1#32)).toNat = max a.toNat (l.toNat - 1) := by
  by_cases z : l = 0#32
  · subst z; unfold larger; have := range32 a
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (0#32 - 1#32).toInt = -1 from rfl]; rw [ite_eq_right (by omega)]; simp
  · have : 1 ≤ l.toNat := by rcases Nat.eq_zero_or_pos l.toNat with h | h; exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) z; exact h
    have s : (l - 1#32).toNat = l.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    rw [larger_nat (by omega) (by omega), s]

variable (g : Good nm D env m)
include g
abbrev Keeps (nm : W → Name) (D : Declares) (env : Env) (m : M) {α : Type} (o : Outcome (α × M)) : Prop := o.ifReturns fun r => Kept nm D env m r.2

theorem addBound (i : W) : Keeps nm D env m (m.AddBound i) := by
  unfold Compiled.Diesis.Rules.Rules.AddBound
  split
  · exact Kept.refl g
  · rename_i h
    have := range32 i
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, show (16777216#32).toInt = 16777216 from rfl, show (0#32).toInt = 0 from rfl] at h
    have s : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    exact addTerm g _ _ _ _ _ _ _ (.bvar i.toNat) (by decide) (by decide) (.inl rfl) (by omega) (fun T t _ k a _ _ => a ▸ .bvar k) (fun n h => by simp only [looseBVarsBounded, decide_eq_true_eq]; omega)
      (by decide) (fun d => by simp [WS]) (fun _ _ _ => rfl) (fun h => absurd h (by decide))

theorem addFree (i ty : W) : Keeps nm D env m (m.AddFree i ty) := by
  unfold Compiled.Diesis.Rules.Rules.AddFree
  run g
  split
  · exact Kept.refl g
  split
  · rename_i h' h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
    split
    · rename_i q
      have := range32 i; have := range32 (node m ty).Fresh; have := ox.small
      simp only [Bool.or_eq_true, not_or, BitVec.slt_eq_decide, decide_eq_true_eq, show (0#32).toInt = 0 from rfl] at h'
      simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at q
      have ne : i.toNat ≠ 2147483647 := fun e => h'.2 (BitVec.eq_of_toNat_eq e)
      have s : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
      exact addTerm g _ _ _ _ _ _ _ (.fvar i.toNat x) (by decide) (by decide) (marked_two _) (by decide) (fun T t le k a b _ => a ▸ .fvar k (b ▸ ex.grow le)) (fun n h => rfl)
        (by omega) (fun d => by simp only [WS, ox.fresh]; omega) (fun h => plainFree (ox.plain h)) (fun h => absurd h (by decide))
    · exact Kept.refl g
  · exact Kept.refl g

theorem addSort (l : W) : Keeps nm D env m (m.AddSort l) := by
  unfold Compiled.Diesis.Rules.Rules.AddSort
  run g
  split
  · rename_i h; obtain ⟨x, ex, px⟩ := g.isLevel (of_decide_eq_true h)
    exact addTerm g _ _ _ _ _ _ _ (.sort x) (by decide) (by decide) (marked_two _) (by decide) (fun T t le k a b _ => .sort k (a ▸ ex.grow le)) (fun n h => rfl)
        (by decide) (fun d => by simp [WS]) (fun h => plainSort (px h)) (fun h => absurd h (by decide))
  · exact Kept.refl g

theorem addConstant (n ls : W) : Keeps nm D env m (m.AddConstant n ls) := by
  unfold Compiled.Diesis.Rules.Rules.AddConstant
  run g
  split
  · rename_i h; obtain ⟨x, ex, px, _⟩ := g.isLevels (t := ls) (by simpa using h)
    exact addTerm g _ _ _ _ _ _ _ (.const (nm n) x) (by decide) (by decide) (marked_two _) (by decide) (fun T t le k a b _ => a ▸ .const k (b ▸ ex.grow le)) (fun n h => rfl)
        (by decide) (fun d => by simp [WS]) (fun h => plainConst (px h)) (fun h => absurd h (by decide))
  · exact Kept.refl g

omit g in
/-- One argument more. -/
theorem one_more {x : N} {e : Expr} (ox : TermOk x e) (none : kind x ≠ 5#32 → e.getAppArgs = []) (few : ¬(if kind x = 5#32 then x.Third + 1#32 else 1#32).slt 1#32 = true) (a : Expr) :
    (if kind x = 5#32 then x.Third + 1#32 else 1#32).toNat = (Expr.app e a).getAppArgs.length ∧ (if kind x = 5#32 then x.Third + 1#32 else 1#32).toNat < 2 ^ 31 := by
  simp only [getAppArgs, List.length_append, List.length_singleton]
  by_cases five : kind x = 5#32
  · simp only [ite_eq_left five] at few ⊢
    obtain ⟨a1, a2⟩ := ox.arguments five
    have := range32 (x.Third + 1#32)
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (1#32).toInt = 1 from rfl] at few
    have : (x.Third + 1#32).toNat = x.Third.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    omega
  · simp only [ite_eq_right five, none five]; decide

theorem addApply (f a : W) : Keeps nm D env m (m.AddApply f a) := by
  unfold Compiled.Diesis.Rules.Rules.AddApply
  run g
  split
  · rename_i h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
    split
    · rename_i h'; obtain ⟨y, ey, oy⟩ := g.isTerm (of_decide_eq_true h')
      have count := one_more ox ex.noArguments
      generalize (if kind (node m f) = 5#32 then (node m f).Third + 1#32 else 1#32) = c at count ⊢
      split
      · exact Kept.refl g
      · rename_i few
        have b1 := ox.few; have b2 := oy.few; have s1 := ox.small; have s2 := oy.small
        have ln := larger_nat (a := loose (node m f)) (b := loose (node m a)) (by omega) (by omega)
        have fn := larger_nat ox.small oy.small
        have two := two_or (marked_two (node m f)) (marked_two (node m a))
        exact addTerm g _ _ _ _ _ _ _ (.app x y) (by decide) (by decide) two.1 (by omega) (fun T t le k p q _ => .app k (p ▸ ex.grow le) (q ▸ ey.grow le))
          (fun n h => by simp only [looseBVarsBounded, ox.loose n (by omega), oy.loose n (by omega), Bool.and_self]) (by omega) (fun d => by simp only [WS, ox.fresh, oy.fresh]; omega)
          (fun h => plainApp (ox.plain (two.2 h).1) (oy.plain (two.2 h).2)) (fun _ => count few y)
    · exact Kept.refl g
  · exact Kept.refl g

theorem addBinder (lambda : Bool) (f a : W) : Keeps nm D env m (m.AddBinder lambda f a) := by
  unfold Compiled.Diesis.Rules.Rules.AddBinder
  run g
  split
  · rename_i h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
    split
    · rename_i h'; obtain ⟨y, ey, oy⟩ := g.isTerm (of_decide_eq_true h')
      have b1 := ox.few; have b2 := oy.few
      have ln := under_one _ _ b1 b2
      have fn := larger_nat ox.small oy.small
      have two := two_or (marked_two (node m f)) (marked_two (node m a))
      have fs : (larger (node m f).Fresh (node m a).Fresh).toNat < 2 ^ 31 := by have := ox.small; have := oy.small; omega
      cases lambda
      · exact addTerm g _ _ _ _ _ _ _ (.forallE x y) (by decide) (by decide) two.1 (by omega) (fun T t le k p q _ => .pi k (p ▸ ex.grow le) (q ▸ ey.grow le))
          (fun n h => by simp only [looseBVarsBounded, ox.loose n (by omega), oy.loose (n + 1) (by omega), Bool.and_self]) fs (fun d => by simp only [WS, ox.fresh, oy.fresh]; omega)
          (fun h => plainPi (ox.plain (two.2 h).1) (oy.plain (two.2 h).2)) (fun h => absurd h (by decide))
      · exact addTerm g _ _ _ _ _ _ _ (.lam x y) (by decide) (by decide) two.1 (by omega) (fun T t le k p q _ => .lam k (p ▸ ex.grow le) (q ▸ ey.grow le))
          (fun n h => by simp only [looseBVarsBounded, ox.loose n (by omega), oy.loose (n + 1) (by omega), Bool.and_self]) fs (fun d => by simp only [WS, ox.fresh, oy.fresh]; omega)
          (fun h => plainLam (ox.plain (two.2 h).1) (oy.plain (two.2 h).2)) (fun h => absurd h (by decide))
    · exact Kept.refl g
  · exact Kept.refl g

theorem addLet (f a b : W) : Keeps nm D env m (m.AddLet f a b) := by
  unfold Compiled.Diesis.Rules.Rules.AddLet
  run g
  split
  · rename_i h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
    split
    · rename_i h'; obtain ⟨y, ey, oy⟩ := g.isTerm (of_decide_eq_true h')
      split
      · rename_i h''; obtain ⟨z, ez, oz⟩ := g.isTerm (of_decide_eq_true h'')
        have b1 := ox.few; have b2 := oy.few; have b3 := oz.few
        have l1 := larger_nat (a := loose (node m f)) (b := loose (node m a)) (by omega) (by omega)
        have ln := under_one (larger (loose (node m f)) (loose (node m a))) _ (by omega) b3
        have s1 := ox.small; have s2 := oy.small; have s3 := oz.small
        have f1 := larger_nat ox.small oy.small
        have fn := larger_nat (a := larger (node m f).Fresh (node m a).Fresh) (by omega) oz.small
        have two := two_or (marked_two (node m f)) (marked_two (node m a))
        have three := two_or two.1 (marked_two (node m b))
        exact addTerm g _ _ _ _ _ _ _ (.letE x y z) (by decide) (by decide) three.1 (by omega) (fun T t le k p q r => .letE k (p ▸ ex.grow le) (q ▸ ey.grow le) (r ▸ ez.grow le))
          (fun n h => by simp only [looseBVarsBounded, ox.loose n (by omega), oy.loose n (by omega), oz.loose (n + 1) (by omega), Bool.and_self]) (by omega) (fun d => by simp only [WS, ox.fresh, oy.fresh, oz.fresh]; omega)
          (fun h => plainLet (ox.plain (two.2 (three.2 h).1).1) (oy.plain (two.2 (three.2 h).1).2) (oz.plain (three.2 h).2)) (fun h => absurd h (by decide))
      · exact Kept.refl g
    · exact Kept.refl g
  · exact Kept.refl g

theorem addProjection (n i e : W) : Keeps nm D env m (m.AddProjection n i e) := by
  unfold Compiled.Diesis.Rules.Rules.AddProjection
  run g
  split
  · exact Kept.refl g
  split
  · rename_i h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
    exact addTerm g _ _ _ _ _ _ _ (.proj (nm n) i.toNat x) (by decide) (by decide) (marked_two _) (by have := ox.few; omega) (fun T t le k p q r => p ▸ q ▸ .proj k (r ▸ ex.grow le))
      ox.loose ox.small (fun d => by simp only [WS, ox.fresh]) (fun h => plainProj (ox.plain h)) (fun h => absurd h (by decide))
  · exact Kept.refl g

theorem addNumber_is (v : BigInteger) : (m.AddNumber v).ifReturns fun r => Kept nm D env m r.2 ∧ (r.1 ≠ 0#32 → 0 ≤ v.value ∧ Ex (table r.2) nm r.1 (.lit (.natVal v.value.toNat))) := by
  unfold Compiled.Diesis.Rules.Rules.AddNumber
  split
  · exact ⟨Kept.refl g, fun h => absurd rfl h⟩
  rename_i pos
  have pos : 0 ≤ v.value := by
    simp only [BigInteger.sign] at pos
    split at pos
    · exact absurd rfl pos
    · omega
  have most : (BigInteger.of 2147483647).value = 2147483647 := rfl
  have node_ (n : Nat) (T : Table) (t : W) (h9 : kind (T.node t) = 9#32) (hp : marked (T.node t) = 0#32) (hl : loose (T.node t) = 0#32) (hf : (T.node t).Fresh = 0#32) : NodeOk T nm t :=
    .term (e := .lit (.natVal (T.value t))) (by rw [h9]; decide) (by rw [h9]; decide) (.nat h9) ⟨by rw [hl]; decide, fun _ _ => rfl, by rw [hf]; decide, fun d => by rw [hf]; simp [WS], fun _ _ _ => rfl,
      fun h => by rw [h9] at h; exact absurd h (by decide)⟩
  split
  · rename_i large
    simp only [BigInteger.lt, most, decide_eq_true_eq] at large
    unfold Compiled.Diesis.Rules.Rules.HasRoom
    simp only [Outcome.value_bind]
    split
    case isFalse => exact ⟨Kept.refl g, fun h => absurd rfl h⟩
    refine bound (pushNumber g v) fun r k => ?_
    obtain ⟨k, there, is⟩ := k
    refine Outcome.ifReturns_mono (addNode k.good _ _ _ _ _ _ _ (by decide) (.inl rfl) (by decide) v.value.toNat (fun _ => .inr ⟨by decide, there, by rw [is]; exact pos, by rw [is]⟩) (fun h => absurd rfl h) ?_) fun _ l => ⟨k.trans l.1, fun _ => ⟨pos, l.2.2 ▸ .nat l.2.1.1⟩⟩
    rintro T t x _ e _ k p l _ _ _ f; subst e; exact node_ 0 T t k p l f
  · rename_i small
    simp only [BigInteger.lt, most, decide_eq_true_eq] at small
    unfold BigInteger.toInt32 BigInteger.toSigned
    rw [ite_eq_left (by simp; omega)]
    refine Outcome.ifReturns_mono (addNode g _ _ _ _ _ _ _ (by decide) (.inl rfl) (by decide) v.value.toNat (fun _ => .inl ⟨rfl, ?_⟩) (fun h => absurd rfl h) ?_) fun _ l => ⟨l.1, fun _ => ⟨pos, l.2.2 ▸ .nat l.2.1.1⟩⟩
    · rw [BitVec.toNat_ofInt]; simp; omega
    · rintro T t x _ e _ k p l _ _ _ f; subst e; exact node_ 0 T t k p l f

theorem addNumber (v : BigInteger) : Keeps nm D env m (m.AddNumber v) := Outcome.ifReturns_mono (addNumber_is g v) fun _ h => h.1

theorem addNoValues : Keeps nm D env m m.AddNoValues :=
  add0 g _ _ _ _ _ _ _ (by decide) (by decide) (.inl rfl) (by decide) fun T t _ k p l _ _ c f => .values (.inr k) (.nil k) (by simp) (by rw [c]; rfl) (by decide) (by rw [f]; decide) (by rw [f]; simp)

theorem addValues (r v : W) : Keeps nm D env m (m.AddValues r v) := by
  unfold Compiled.Diesis.Rules.Rules.AddValues
  run g
  split
  · rename_i h; obtain ⟨vs, ev, cl, n, s, fs, fr⟩ := g.isValues (t := r) (by simpa using h)
    split
    · rename_i h; obtain ⟨x, ex, ox⟩ := g.isTerm (of_decide_eq_true h)
      split
      · rename_i q
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at q
        have ne : (node m r).Third.toNat ≠ 2147483647 := fun e => q.2 (BitVec.eq_of_toNat_eq e)
        have fn := larger_nat fs ox.small
        have s' := ox.small
        have up : ((node m r).Third + 1#32).toNat = (node m r).Third.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have two := two_or (marked_two (node m r)) (marked_two (node m v))
        refine add0 g _ _ _ _ _ _ _ (by decide) (by decide) two.1 (by decide) fun T t le k p l a b c f => ?_
        refine .values (vs := x :: vs) (.inl k) (.cons k (a ▸ ev.grow le) (b ▸ ex.grow le)) ?_ (by rw [c, up, n]; rfl) (by simp; omega) (by rw [f]; omega) (fun d => ?_)
        · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨ox.loose 0 (by rw [q.1]; decide), cl⟩
        · simp only [List.mem_cons, forall_eq_or_imp]; rw [fr, ox.fresh, f]; omega
      · exact Kept.refl g
    · exact Kept.refl g
  · exact Kept.refl g

theorem addLevel (k p a b : W) (l : Level) (hk : 16 ≤ k.toNat ∧ k.toNat ≤ 20) (hp : p = 0#32 ∨ p = 32#32) (pl : p = 0#32 → Plain (.level l))
    (ex : ∀ (T : Table) (t : W), (table m).Le T → kind (T.node t) = k → (T.node t).First = a → (T.node t).Second = b → Lv T nm t l) : Keeps nm D env m (m.Add k 0#32 p a b 0#32 0#32) :=
  add0 g _ _ _ _ _ _ _ (by omega) (by rintro rfl; simp at hk) hp (by decide) fun T t le q1 q2 q3 q4 q5 _ _ => .level (by rw [q1]; exact hk.1) (by rw [q1]; exact hk.2) (ex T t le q1 q4 q5) (by rw [q2]; exact pl) q3

theorem addZero : Keeps nm D env m m.AddZero := addLevel g _ _ _ _ .zero (by decide) (.inl rfl) (fun _ _ _ => rfl) fun _ _ _ k _ _ => .zero k

theorem addParameter (n : W) : Keeps nm D env m (m.AddParameter n) := addLevel g _ _ _ _ (.param (nm n)) (by decide) (.inr rfl) (fun h => absurd h (by decide)) fun _ _ _ k a _ => a ▸ .param k

theorem addSuccessor (l : W) : Keeps nm D env m (m.AddSuccessor l) := by
  unfold Compiled.Diesis.Rules.Rules.AddSuccessor
  run g
  split
  · rename_i h; obtain ⟨x, ex, px⟩ := g.isLevel (of_decide_eq_true h)
    exact addLevel g _ _ _ _ (.succ x) (by decide) (marked_two _) (fun h => plainSucc (px h)) fun T t le k a _ => .succ k (a ▸ ex.grow le)
  · exact Kept.refl g

theorem addMaximum (i : Bool) (l r : W) : Keeps nm D env m (m.AddMaximum i l r) := by
  unfold Compiled.Diesis.Rules.Rules.AddMaximum
  run g
  split
  · rename_i h; obtain ⟨x, ex, px⟩ := g.isLevel (of_decide_eq_true h)
    split
    · rename_i h; obtain ⟨y, ey, py⟩ := g.isLevel (of_decide_eq_true h)
      have two := two_or (marked_two (node m l)) (marked_two (node m r))
      cases i
      · exact addLevel g _ _ _ _ (.max x y) (by decide) two.1 (fun h => plainMax (px (two.2 h).1) (py (two.2 h).2)) fun T t le k a b => .max k (a ▸ ex.grow le) (b ▸ ey.grow le)
      · exact addLevel g _ _ _ _ (.imax x y) (by decide) two.1 (fun h => plainImax (px (two.2 h).1) (py (two.2 h).2)) fun T t le k a b => .imax k (a ▸ ex.grow le) (b ▸ ey.grow le)
    · exact Kept.refl g
  · exact Kept.refl g

theorem addNoLevels : Keeps nm D env m m.AddNoLevels :=
  add0 g _ _ _ _ _ _ _ (by decide) (by decide) (.inl rfl) (by decide) fun T t _ k p l _ _ c f => .levels (.inl k) (.nil k) (fun _ _ _ => rfl) l (by rw [c]; rfl) (by decide)

theorem addLevels (l r : W) : Keeps nm D env m (m.AddLevels l r) := by
  unfold Compiled.Diesis.Rules.Rules.AddLevels
  run g
  split
  · rename_i h; obtain ⟨x, ex, px⟩ := g.isLevel (of_decide_eq_true h)
    split
    · rename_i h; obtain ⟨ls, ey, py, n, s⟩ := g.isLevels (t := r) (by simp at h; exact h.1)
      · have ne : (node m r).Third.toNat ≠ 2147483647 := fun e => by simp at h; exact h.2 (BitVec.eq_of_toNat_eq e)
        have up : ((node m r).Third + 1#32).toNat = (node m r).Third.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have two := two_or (marked_two (node m l)) (marked_two (node m r))
        exact add0 g _ _ _ _ _ _ _ (by decide) (by decide) two.1 (by decide) fun T t le k p o a b c f =>
          .levels (ls := x :: ls) (.inr k) (.cons k (a ▸ ex.grow le) (b ▸ ey.grow le)) (fun h => plainCons (px (two.2 (p ▸ h)).1) (py (two.2 (p ▸ h)).2)) o (by rw [c, up, n]; rfl) (by simp; omega)
    · exact Kept.refl g
  · exact Kept.refl g

theorem addAssumption (z : Bool) (q r : W) : Keeps nm D env m (m.AddAssumption z q r) := by
  unfold Compiled.Diesis.Rules.Rules.AddAssumption
  run g
  split
  · rename_i h
    split
    · rename_i h'; obtain ⟨hs, eh⟩ := g.isAssumptions (t := r) (of_decide_eq_true h')
      cases z
      · exact add0 g _ _ _ _ _ _ _ (by decide) (by decide) (.inl rfl) (by decide) fun T t le k _ _ a b _ _ =>
          .assumes (.inr k) (.positive k (by rw [a, le.at (T := table m) h (by decide)]; exact h) (b ▸ eh.grow le))
      · exact add0 g _ _ _ _ _ _ _ (by decide) (by decide) (.inl rfl) (by decide) fun T t le k _ _ a b _ _ =>
          .assumes (.inl k) (.zero k (by rw [a, le.at (T := table m) h (by decide)]; exact h) (b ▸ eh.grow le))
    · exact Kept.refl g
  · exact Kept.refl g
end Allegro
