-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Begin
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules of reduction. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### Arguments and binders -/

theorem ws_app {d : Nat} : ∀ {as : List Expr} {f : Expr}, WS d (mkAppN f as) ↔ WS d f ∧ ∀ a ∈ as, WS d a
  | [], f => by simp [mkAppN]
  | a :: as, f => by simp only [mkAppN, ws_app (as := as), WS, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Two applications with the same arguments. -/
theorem Both.terms (g : Good nm D env m) {n l r f f'} (h : Both (table m) n l r f f') {a b : Expr} (x : Ex (table m) nm f a) (y : Ex (table m) nm f' b) :
    ∃ as, Ex (table m) nm l (mkAppN a as) ∧ Ex (table m) nm r (mkAppN b as) := by
  induction h with
  | zero => exact ⟨[], x, y⟩
  | @succ n l r _ _ k k' e _ ih =>
    obtain ⟨as, p, q⟩ := ih x y
    obtain ⟨w, z, _⟩ := g.isTerm (t := l) (by rw [← table_node, k]; decide)
    cases z with
    | @app _ _ c _ _ z =>
      refine ⟨as ++ [c], ?_, ?_⟩
      · rw [mkAppN_append]; exact .app k p z
      · rw [mkAppN_append]; exact .app k' q (e ▸ z)
    | _ => simp_all

/-- The term under so many lambdas, or function types. -/
inductive Lams : Nat → Expr → Expr → Prop
  | zero {b} : Lams 0 b b
  | succ {n t e b} : Lams n e b → Lams (n + 1) (.lam t e) b
inductive Pis : Nat → Expr → Expr → Prop
  | zero {b} : Pis 0 b b
  | succ {n t e b} : Pis n e b → Pis (n + 1) (.forallE t e) b

theorem Below.lams {n t r} (h : Below T 6#32 n t r) {e : Expr} (x : Ex T nm t e) : ∃ b, Ex T nm r b ∧ Lams n e b := by
  induction h generalizing e with
  | zero => exact ⟨e, x, .zero⟩
  | succ k _ ih => cases x with
    | lam _ _ y => obtain ⟨b, p, q⟩ := ih y; exact ⟨b, p, .succ q⟩
    | _ => simp_all
theorem Below.pis {n t r} (h : Below T 7#32 n t r) {e : Expr} (x : Ex T nm t e) : ∃ b, Ex T nm r b ∧ Pis n e b := by
  induction h generalizing e with
  | zero => exact ⟨e, x, .zero⟩
  | succ k _ ih => cases x with
    | pi _ _ y => obtain ⟨b, p, q⟩ := ih y; exact ⟨b, p, .succ q⟩
    | _ => simp_all

/-- Many lambdas take their arguments. -/
theorem betaMany {d : Nat} : ∀ {n : Nat} {e b : Expr}, Lams n e b → ∀ {as : List Expr}, as.length = n → ∀ ws, Red env d (mkAppN (e.instantiateList ws) as) (b.instantiateList (as.reverse ++ ws))
  | _, _, _, .zero, as, h, ws => by cases as with | nil => exact .refl | cons => simp at h
  | _, _, _, .succ l, as, h, ws => by
    cases as with
    | nil => simp at h
    | cons a as =>
      rw [mkAppN, instantiateList, List.reverse_cons, List.append_assoc]
      refine .trans (spineFn .beta) ?_
      rw [← instantiateList_cons]
      exact betaMany l (by simpa using h) (a :: ws)

/-! ### The rules -/

variable (wf : EnvWF env) (g : Good nm D env m)
include wf g

theorem inTurn_kept (a b : W) : Keeps nm D env m (m.InTurn a b) := by
  unfold Compiled.Diesis.Rules.Rules.InTurn
  run g
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, _, p, q, r⟩ := g.ofReduces h.1
    exact step wf g _ _ _ ⟨_, _, p, q, r⟩
  · exact Kept.refl g

/-- What is applied reduces, and its last arguments stay. -/
theorem congruence (before s t n f f' : W) (b : Both (table m) n.toNat s t f f') (h : ∃ a b, Ex (table m) nm f a ∧ Ex (table m) nm f' b ∧ ∀ d, WS d a → Red env d a b) : Keeps nm D env m (m.Step before s t) := by
  obtain ⟨a, a', x, y, r⟩ := h
  obtain ⟨as, p, q⟩ := b.terms g x y
  exact step wf g _ _ _ ⟨_, _, p, q, fun d w => spineFn (r d (ws_app.1 w).1)⟩

theorem beta_kept (before s n f t : W) : Keeps nm D env m (m.Beta before s n f t) := by
  unfold Compiled.Diesis.Rules.Rules.Beta
  simp only [arguments_is g, Outcome.value_bind]
  split
  · exact Kept.refl g
  rename_i pos
  refine bound (sameArguments_is g _ _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨small, u, u', both⟩ := hb rfl
  refine bound (function_is g _ _) fun x hx => ?_
  refine bound (function_is g _ _) fun y hy => ?_
  have hn : n.toNat < 2 ^ 31 ∧ 1 ≤ n.toNat := by
    have := range32 n; simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (1#32).toInt = 1 from rfl] at pos; omega
  refine bound (under_is g _ _ _ hn.1) fun z hz => ?_
  refine bound (withValues_is g _ _ _ _) fun w hw => ?_
  split
  · exact Kept.refl g
  rename_i nz
  refine bound (function_is g _ _) fun v hv => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  subst e
  have kinds (h : 1 ≤ (argumentsOf (node m x)).toNat) := (g.oneLess (t := x) h).1
  have zn : z ≠ 0#32 := by
    rintro rfl
    rcases hw with h | ⟨_, h⟩ | ⟨_, _, h, _⟩
    · exact nz h
    · exact nz h
    · exact g.notZero h rfl
  have hz := hz.resolve_left zn
  have yn : y ≠ 0#32 := by
    rintro rfl
    obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    rw [hk] at hz
    cases hz with
    | succ k _ => rw [table_node, g.first] at k; exact absurd k (by decide)
  obtain ⟨many, hy⟩ := hy.resolve_left yn
  have five := kinds (by omega)
  have xn : x ≠ 0#32 := by rintro rfl; rw [g.first] at five; exact absurd five (by decide)
  have e1 := (hx.resolve_left xn).2.one both.left
  have e2 := (hv.resolve_left nz).2.one both.right
  rw [← e1, ← e2] at both
  obtain ⟨e, xe, _⟩ := g.isTerm (t := x) (by rw [five]; decide)
  obtain ⟨h, as, p, q, rfl⟩ := hy.parts xe
  obtain ⟨b, p', l⟩ := hz.lams p
  refine congruence wf g _ _ _ _ _ _ both ⟨_, _, xe, g.closes hw p' q nz, fun d _ => ?_⟩
  have := betaMany (env := env) (d := d) l (as := as.reverse) (by simpa using q.length) []
  simpa [instantiateList_nil] using this

omit wf in
theorem isOneValue_is (t v : W) : (m.IsOneValue t v).ifReturns fun b => b = true → ∃ x, Ex (table m) nm v x ∧ Last (table m) nm (1#32).toNat t [x] ∧ Vals (table m) nm t [x] ∧ x.looseBVarsBounded 0 = true := by
  unfold Compiled.Diesis.Rules.Rules.IsOneValue
  run g
  simp only [Outcome.value_ifReturns, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨k, one, rfl⟩
  obtain ⟨vs, x, cl, n, _⟩ := g.isValues (.inl k)
  rw [one] at n
  cases x with
  | nil k' => simp_all
  | cons _ l y =>
    cases l with
    | nil h => exact ⟨_, y, .succ (.inr k) y .zero, .cons k (.nil h) y, cl _ (by simp)⟩
    | cons => simp at n

theorem letValue_kept (before s v f : W) : Keeps nm D env m (m.LetValue before s v f) := by
  unfold Compiled.Diesis.Rules.Rules.LetValue
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  refine bound (isOneValue_is g _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨x, hx, l, _⟩ := hb rfl
  refine bound (withValues_is g _ _ _ _) fun w hw => ?_
  split
  · exact Kept.refl g
  rename_i nz
  obtain ⟨e, xe, _⟩ := g.isTerm (t := s) (by rw [k]; decide)
  cases xe with
  | letE _ a b c =>
    refine step wf g _ _ _ ⟨_, _, .letE k a b c, g.closes hw c l nz, fun d _ => ?_⟩
    rw [instantiateList_cons, instantiateList_nil, hx.one b]; exact .zeta
  | _ => simp_all

theorem applied_kept (before s n f t : W) : Keeps nm D env m (m.Applied before s n f t) := by
  unfold Compiled.Diesis.Rules.Rules.Applied
  split
  · exact Kept.refl g
  rename_i nf
  refine bound (sameArguments_is g _ _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨small, u, u', both⟩ := hb rfl
  refine bound (function_is g _ _) fun x hx => ?_
  refine bound (reducedBy_is g _ _ nf) fun w hw => ?_
  split
  · exact Kept.refl g
  rename_i nz
  refine bound (function_is g _ _) fun v hv => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  subst e
  obtain ⟨a, b, p, q, r⟩ := hw nz
  rw [← (hx.resolve_left (g.notZero p)).2.one both.left, ← (hv.resolve_left nz).2.one both.right] at both
  exact congruence wf g _ _ _ _ _ _ both ⟨a, b, p, q, r⟩

omit wf in
theorem Good.isConstant {t : W} (k : kind (node m t) = 4#32) : ∃ us, Lvs (table m) nm (node m t).Second us ∧ Ex (table m) nm t (.const (nm (node m t).First) us) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | const _ l => exact ⟨_, l, .const k l⟩
  | _ => simp_all

theorem unfold_kept (before s f t : W) : Keeps nm D env m (m.Unfold before s f t) := by
  unfold Compiled.Diesis.Rules.Rules.Unfold
  simp only [arguments_is g, Outcome.value_bind]
  refine bound (sameArguments_is g _ _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨small, u, u', both⟩ := hb rfl
  refine bound (function_is g _ _) fun x hx => ?_
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  obtain ⟨_, count⟩ := hb rfl
  refine bound (withLevels_is g _ _ _) fun w hw => ?_
  split
  · exact Kept.refl g
  rename_i nz
  refine bound (function_is g _ _) fun v hv => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  subst e
  obtain ⟨us, l, p⟩ := g.isConstant k.1
  rw [← (hx.resolve_left (g.notZero p)).2.one both.left, ← (hv.resolve_left nz).2.one both.right] at both
  obtain ⟨cv, value, hint, found, q⟩ := g.constants.value _ k.2
  obtain ⟨ci, ty, found', params, _⟩ := g.constants.type _ (by rw [k.2]; decide)
  obtain rfl := Option.some.inj (found.symm.trans found')
  have q' : Ex (table m) nm w (value.instantiateLevelParams (D.parameters (node m x).First) us) := g.levelled (x := .term value) hw q l nz
  refine congruence wf g _ _ _ _ _ _ both ⟨_, _, p, q', fun d _ => .delta ?_⟩
  simp only [unfoldDefinition, getAppFn, found, getAppArgs, mkAppN, ← params]
  rw [ite_eq_left (by rw [count us l, ← params]; try rfl)]; try rfl
end Allegro
