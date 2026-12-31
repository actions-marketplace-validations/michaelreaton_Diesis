-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Eta
import Allegro.Reduce
import Allegro.Telescopes
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The head and the arguments of an application, by numbers and as terms, and what the facts about the environment say. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### Arguments -/

theorem Good.count (g : Good nm D env m) {t : W} {e : Expr} (x : Ex (table m) nm t e) : (argumentsOf (node m t)).toNat = e.getAppArgs.length := by
  unfold argumentsOf
  split
  · rename_i k; exact ((g.ok x).arguments k).1
  · rename_i k; rw [x.noArguments k]; rfl

/-- An application without its last arguments. -/
theorem Taken.view {n : Nat} {t r : W} {e : Expr} (h : Taken T n t r) (x : Ex T nm t e) : ∃ f, Ex T nm r f ∧ n ≤ e.getAppArgs.length ∧ f.getAppFn = e.getAppFn ∧ f.getAppArgs = e.getAppArgs.take (e.getAppArgs.length - n) := by
  obtain ⟨f, as, y, l, rfl⟩ := h.parts x
  have := l.length
  refine ⟨f, y, ?_, (getAppFn_mkAppN _ _).symm, ?_⟩
  · rw [getAppArgs_mkAppN, List.length_append, List.length_reverse]; omega
  · rw [getAppArgs_mkAppN, List.length_append, List.length_reverse, this, Nat.add_sub_cancel, List.take_left']; rfl

/-- The last arguments, from the last one on. -/
theorem Last.arguments {n : Nat} {t : W} {vs : List Expr} (l : Last T nm n t vs) : ∀ {e : Expr}, Ex T nm t e → n ≤ e.getAppArgs.length ∧ vs = (e.getAppArgs.drop (e.getAppArgs.length - n)).reverse := by
  induction l with
  | zero => intro e _; simp
  | succ k y _ ih =>
    intro e x
    cases x with
    | app _ x1 x2 =>
      obtain ⟨a, b⟩ := ih x1
      cases y.one x2
      simp only [getAppArgs, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_add_right, List.drop_append_of_le_length (by omega), List.reverse_append, ← b]; rfl
    | _ => rcases k with k | k <;> simp_all

theorem function_view (g : Good nm D env m) (t n : W) : (m.Function t n).ifReturns fun r => ∀ e, Ex (table m) nm t e → r ≠ 0#32 →
    ∃ f, Ex (table m) nm r f ∧ n.toNat ≤ e.getAppArgs.length ∧ f.getAppFn = e.getAppFn ∧ f.getAppArgs = e.getAppArgs.take (e.getAppArgs.length - n.toNat) :=
  Outcome.ifReturns_mono (function_is g t n) fun _ h _ x nz => (h.resolve_left nz).2.view x

/-- The head of an application is what stands before all arguments. -/
theorem head_view (g : Good nm D env m) (t : W) : (m.Head t).ifReturns fun r => r ≠ 0#32 → ∀ e, Ex (table m) nm t e → Ex (table m) nm r e.getAppFn := by
  unfold Compiled.Diesis.Rules.Rules.Head
  simp only [arguments_is g, Outcome.value_bind]
  refine Outcome.ifReturns_mono (function_view g _ _) fun r h nz e x => ?_
  obtain ⟨f, y, _, a, b⟩ := h e x nz
  rw [g.count x, Nat.sub_self, List.take_zero] at b
  have := mkAppN_getApp f
  rw [b, a] at this
  exact (show e.getAppFn = f from this) ▸ y

theorem Good.isConst (_ : Good nm D env m) {t : W} {e : Expr} (x : Ex (table m) nm t e) (k : kind (node m t) = 4#32) : ∃ us, Lvs (table m) nm (node m t).Second us ∧ e = .const (nm (node m t).First) us := by
  cases x with
  | const _ l => exact ⟨_, l, rfl⟩
  | _ => simp_all

theorem function_there (g : Good nm D env m) (t n : W) (most : n.toNat ≤ (argumentsOf (node m t)).toNat) : (m.Function t n).ifReturns fun r => Taken (table m) n.toNat t r := by
  have hs := g.countSmall t
  have hn : n.toNat < 2 ^ 31 := by omega
  have rn := range32 n; have ra := range32 (argumentsOf (node m t))
  unfold Compiled.Diesis.Rules.Rules.Function
  simp only [arguments_is g, Outcome.value_bind]
  refine branching (fun h => ?_) fun _ => branching (fun h => ?_) fun _ => ?_
  · simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at h; omega
  · simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at h; omega
  refine loop_ifReturns (fun s => s.1.toNat ≤ n.toNat ∧ Taken (table m) s.1.toNat t s.2 ∧ (argumentsOf (node m s.2)).toNat + s.1.toNat = (argumentsOf (node m t)).toNat) ⟨by simp, .zero, by simp⟩ fun s h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold Compiled.Diesis.Rules.Rules.Function.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat hn h1 lt
    obtain ⟨five, _, less⟩ := g.oneLess (t := s.2) (by omega)
    change (Outcome.bind (m.Term s.2) _).ifReturns _
    run g
    exact ⟨by simp only [up]; omega, by simp only [up]; exact h2.snoc five, by simp only [up]; omega⟩
  · rename_i lt
    exact last_nat hn h1 lt ▸ h2

/-- What the head says of the term, if it is a constant. -/
theorem headed (g : Good nm D env m) (t : W) : (m.Head t).ifReturns fun r => kind (node m r) = 4#32 → ∃ e us, Ex (table m) nm t e ∧ Lvs (table m) nm (node m r).Second us ∧ e.getAppFn = .const (nm (node m r).First) us := by
  unfold Compiled.Diesis.Rules.Rules.Head
  simp only [arguments_is g, Outcome.value_bind]
  refine Outcome.ifReturns_mono (function_there g _ _ (Nat.le_refl _)) fun r h k => ?_
  obtain ⟨e, x⟩ : ∃ e, Ex (table m) nm t e := by
    generalize (argumentsOf (node m t)).toNat = n at h
    cases h with
    | zero => obtain ⟨_, _, x⟩ := g.isConstant k; exact ⟨_, x⟩
    | succ k' _ => obtain ⟨_, x, _⟩ := g.isTerm (t := t) (by rw [← table_node, k']; decide); exact ⟨_, x⟩
  obtain ⟨f, y, _, a, b⟩ := h.view x
  rw [g.count x, Nat.sub_self, List.take_zero] at b
  obtain ⟨us, l, rfl⟩ := g.isConst y k
  exact ⟨e, us, x, l, a.symm⟩

/-- Values that are the last arguments of an application, and the ones before them. -/
inductive Shared (T : Table) : Nat → W → W → W → W → Prop
  | zero {s t} : Shared T 0 s t s t
  | succ {n s t s' t'} : kind (T.node s) = 12#32 → kind (T.node t) = 5#32 → (T.node s).Second = (T.node t).Second → Shared T n (T.node s).First (T.node t).First s' t' → Shared T (n + 1) s t s' t'
theorem Shared.snoc {n s t s' t'} (h : Shared T n s t s' t') (k : kind (T.node s') = 12#32) (k' : kind (T.node t') = 5#32) (e : (T.node s').Second = (T.node t').Second) : Shared T (n + 1) s t (T.node s').First (T.node t').First := by
  induction h with
  | zero => exact .succ k k' e .zero
  | succ a b c _ ih => exact .succ a b c (ih k k' e)

theorem Shared.values {n s t s' t'} (h : Shared T n s t s' t') : ∀ {vs e}, Vals T nm s vs → Ex T nm t e → ∃ ws, Vals T nm s' ws ∧ n ≤ e.getAppArgs.length ∧ vs = (e.getAppArgs.drop (e.getAppArgs.length - n)).reverse ++ ws := by
  induction h with
  | zero => intro vs e v _; exact ⟨vs, v, Nat.zero_le _, by simp⟩
  | succ k k' q _ ih =>
    intro vs e v x
    cases v with
    | nil a => simp_all
    | cons _ v1 v2 =>
      cases x with
      | app _ x1 x2 =>
        obtain ⟨ws, a, b, c⟩ := ih v1 x1
        rw [q] at v2; cases v2.one x2
        simp only [getAppArgs, List.length_append, List.length_singleton]
        refine ⟨ws, a, by omega, ?_⟩
        rw [Nat.add_sub_add_right, List.drop_append_of_le_length (by omega), List.reverse_append, c]; rfl
      | _ => simp_all

theorem withoutArguments_is (g : Good nm D env m) (s t n : W) : (m.WithoutArguments s t n).ifReturns fun r => r = 0#32 ∨ ∃ t', Shared (table m) n.toNat s t r t' := by
  unfold Compiled.Diesis.Rules.Rules.WithoutArguments
  split
  · exact .inl rfl
  rename_i pos
  simp only [arguments_is g, Outcome.value_bind]
  split
  · exact .inl rfl
  rename_i few
  have hn := slt_zero pos
  have most := not_slt (g.countSmall t) hn few
  refine loop_ifReturns (fun s' => s'.1.toNat ≤ n.toNat ∧ Shared (table m) s'.1.toNat s t s'.2.1 s'.2.2 ∧ (argumentsOf (node m s'.2.2)).toNat + s'.1.toNat = (argumentsOf (node m t)).toNat) ⟨by simp, .zero, by simp⟩ fun s' h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold Compiled.Diesis.Rules.Rules.WithoutArguments.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat hn h1 lt
    obtain ⟨five, _, less⟩ := g.oneLess (t := s'.2.2) (by omega)
    change (Outcome.bind (m.Term s'.2.1) fun a => Outcome.bind (m.Term s'.2.2) _).ifReturns _
    run g
    split
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact ⟨by simp only [up]; omega, by simp only [up]; exact h2.snoc e.1 five e.2, by simp only [up]; omega⟩
    · exact .inl rfl
  · rename_i lt
    exact .inr ⟨_, last_nat hn h1 lt ▸ h2⟩

/-! ### What the facts about the environment say -/

section
variable (g : Good nm D env m) {f : W}
include g

theorem Good.ofRecursor (k : says (Allegro.fact m f) = 19#32) : (Allegro.fact m f).Right.toNat < 2 ^ 24 ∧ (Allegro.fact m f).Subject.toNat < 2 ^ 24 ∧ RecursorAt env (nm (Allegro.fact m f).Left) (Allegro.fact m f).Right.toNat (Allegro.fact m f).Subject.toNat := by
  cases g.facts f (by rw [k]; decide) with
  | recursor _ s s' p => exact ⟨s, s', p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofConstructor (k : says (Allegro.fact m f) = 20#32) : (Allegro.fact m f).Right.toNat < 2 ^ 24 ∧ (number (Allegro.fact m f)).toNat < 2 ^ 20 ∧ ConstructorAt env (nm (Allegro.fact m f).Left) (Allegro.fact m f).Right.toNat (number (Allegro.fact m f)).toNat (nm (Allegro.fact m f).Subject) := by
  cases g.facts f (by rw [k]; decide) with
  | constructor _ s s' p => exact ⟨s, s', p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofRule (k : says (Allegro.fact m f) = 21#32) : ((number (Allegro.fact m f)).sshiftRight' 4#32).toNat < 2 ^ 20 ∧ ∃ b, Ex (table m) nm (Allegro.fact m f).Right b ∧ RuleAt env (nm (Allegro.fact m f).Left) (nm (Allegro.fact m f).Subject)
    (has (number (Allegro.fact m f)) 1#32) (has (number (Allegro.fact m f)) 4#32) (has (number (Allegro.fact m f)) 8#32) (has (number (Allegro.fact m f)) 2#32) ((number (Allegro.fact m f)).sshiftRight' 4#32).toNat b := by
  cases g.facts f (by rw [k]; decide) with
  | rule _ s b p => exact ⟨s, _, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofProjections (k : says (Allegro.fact m f) = 22#32) : (Allegro.fact m f).Right.toNat < 2 ^ 24 ∧ ((number (Allegro.fact m f)).sshiftRight' 1#32).toNat < 2 ^ 20 ∧ ProjectionsAt env (nm (Allegro.fact m f).Left) (nm (Allegro.fact m f).Subject) (D.parameters (Allegro.fact m f).Left) (Allegro.fact m f).Right.toNat ((number (Allegro.fact m f)).sshiftRight' 1#32).toNat (has (number (Allegro.fact m f)) 1#32) := by
  cases g.facts f (by rw [k]; decide) with
  | projections _ s s' p => exact ⟨s, s', p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofField (k : says (Allegro.fact m f) = 23#32) : ∃ b, Ex (table m) nm (Allegro.fact m f).Right b ∧ FieldAt env (nm (Allegro.fact m f).Left) (number (Allegro.fact m f)).toNat b := by
  cases g.facts f (by rw [k]; decide) with
  | field _ b p => exact ⟨_, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofEqualLast (k : says (Allegro.fact m f) = 24#32) : ∃ a b as bs, Ex (table m) nm (Allegro.fact m f).Left a ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ Last (table m) nm (number (Allegro.fact m f)).toNat (Allegro.fact m f).Left as ∧
    Last (table m) nm (number (Allegro.fact m f)).toNat (Allegro.fact m f).Right bs ∧ ∀ d, WS d a → WS d b → DefEqList env d as bs := by
  cases g.facts f (by rw [k]; decide) with
  | equalLast _ a b v w p => exact ⟨_, _, _, _, a, b, v, w, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofFits (k : says (Allegro.fact m f) = 25#32) : ∃ e major, Ex (table m) nm (Allegro.fact m f).Left e ∧ Ex (table m) nm (Allegro.fact m f).Right major ∧ ∀ d, WS d e → WS d major → FitsAt env d e major := by
  cases g.facts f (by rw [k]; decide) with
  | fits _ a b p => exact ⟨_, _, a, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofRuleLevels (k : says (Allegro.fact m f) = 26#32) : ∃ ls, Lvs (table m) nm (Allegro.fact m f).Right ls ∧ RuleLevelsAt env (nm (Allegro.fact m f).Left) (nm (Allegro.fact m f).Subject) ls := by
  cases g.facts f (by rw [k]; decide) with
  | ruleLevels _ a p => exact ⟨_, a, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofOpenParameters (k : says (Allegro.fact m f) = 27#32) : (number (Allegro.fact m f)).toNat ≤ 2 ^ 24 ∧ ∃ us r, kind (node m (Allegro.fact m f).Left) = 4#32 ∧ Lvs (table m) nm (node m (Allegro.fact m f).Left).Second us ∧ Ex (table m) nm (Allegro.fact m f).Right r ∧ WS (number (Allegro.fact m f)).toNat r ∧
    OpenedAt env (nm (node m (Allegro.fact m f).Left).First) us (number (Allegro.fact m f)).toNat r := by
  cases g.facts f (by rw [k]; decide) with
  | openParameters _ c b l r w p => exact ⟨b, _, _, c, l, r, w, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofOpenFields (k : says (Allegro.fact m f) = 28#32) : (number (Allegro.fact m f)).toNat ≤ 2 ^ 24 ∧ (Allegro.fact m f).Subject.toNat ≤ 2 ^ 24 ∧ ∃ us r nP nF F, kind (node m (Allegro.fact m f).Left) = 4#32 ∧ Lvs (table m) nm (node m (Allegro.fact m f).Left).Second us ∧ Ex (table m) nm (Allegro.fact m f).Right r ∧ WS (Allegro.fact m f).Subject.toNat r ∧
    ConstructorAt env (nm (node m (Allegro.fact m f).Left).First) nP nF F ∧ (Allegro.fact m f).Subject.toNat = nP + (number (Allegro.fact m f)).toNat ∧ PassedAt env (nm (node m (Allegro.fact m f).Left).First) us nP (number (Allegro.fact m f)).toNat r := by
  cases g.facts f (by rw [k]; decide) with
  | openFields _ c b b' l r w p s q => exact ⟨b, b', _, _, _, _, _, c, l, r, w, p, s, q⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
theorem Good.ofGivesProof (k : says (Allegro.fact m f) = 29#32) : ∃ us, kind (node m (Allegro.fact m f).Left) = 4#32 ∧ Lvs (table m) nm (node m (Allegro.fact m f).Left).Second us ∧
    GivesProofAt env (nm (node m (Allegro.fact m f).Left).First) us (Allegro.fact m f).Right.toNat (number (Allegro.fact m f)).toNat := by
  cases g.facts f (by rw [k]; decide) with
  | givesProof _ c l p => exact ⟨_, c, l, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all
end
end Allegro
