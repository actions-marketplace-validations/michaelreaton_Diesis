-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Numbers
import Allegro.Open
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules for types. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### Writing facts about types -/

theorem typed_is (all : Bool) : Compiled.Diesis.Rules.Rules.Typed all = .value (if all then 3#32 else 4#32) := rfl

theorem sayTyped (g : Good nm D env m) (all : Bool) {l r : W} {e t : Expr} (x : Ex (table m) nm l e) (y : Ex (table m) nm r t) (h : ∀ d, WS d e → Infer env (grade all) d e t) (i s : W)
    (hi : i &&& 31#32 = if all then 3#32 else 4#32) : Keeps nm D env m (m.Say i l r s) :=
  say g _ _ _ _ fun _ => .typed all (by rw [says_of, hi]) x y h

theorem sayType (g : Good nm D env m) (all : Bool) {l r : W} {e : Expr} {u : Level} (x : Ex (table m) nm l e) (y : Lv (table m) nm r u) (h : ∀ d, WS d e → ∃ s, Infer env (grade all) d e s ∧ Red env d s (.sort u)) (i s : W)
    (hi : i &&& 31#32 = if all then 5#32 else 6#32) : Keeps nm D env m (m.Say i l r s) :=
  say g _ _ _ _ fun _ => .isType all (by rw [says_of, hi]) x y h

theorem isTypeFact_is (g : Good nm D env m) (f k t : W) : (m.IsTypeFact f k t).ifReturns fun b => b = true → says (fact m f) = k ∧ (fact m f).Left = t := by
  unfold Compiled.Diesis.Rules.Rules.IsTypeFact
  run g
  simp

theorem Good.isSort (g : Good nm D env m) {t : W} (k : kind (node m t) = 3#32) : ∃ u, Lv (table m) nm (node m t).First u ∧ Ex (table m) nm t (.sort u) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | sort _ l => exact ⟨_, l, .sort k l⟩
  | _ => simp_all

theorem Good.isFree (g : Good nm D env m) {t : W} (k : kind (node m t) = 2#32) : ∃ ty, Ex (table m) nm (node m t).Second ty ∧ Ex (table m) nm t (.fvar (node m t).First.toNat ty) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | fvar _ l => exact ⟨_, l, .fvar k l⟩
  | _ => simp_all

variable (wf : EnvWF env) (g : Good nm D env m)

/-! ### Terms without parts -/

include g in
theorem leaf_kept (t : W) (all : Bool) (w s : W) : Keeps nm D env m (m.Leaf t all w s) := by
  have hi : (if all then 3#32 else 4#32 : W) &&& 31#32 = if all then 3#32 else 4#32 := by cases all <;> decide
  unfold Compiled.Diesis.Rules.Rules.Leaf
  run g
  simp only [typed_is, Outcome.value_bind]
  split
  · rename_i k
    split
    case isFalse => exact Kept.refl g
    rename_i k'
    unfold Compiled.Diesis.Rules.Rules.IsSuccessor
    run g
    split
    case isFalse => exact Kept.refl g
    rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨u, l, x⟩ := g.isSort k
    refine sayTyped g all x (t := .sort (.succ u)) (.sort k' (.succ h.1 ?_)) (fun d _ => .sort) _ _ hi
    rw [table_node, table_node, h.2]; exact l
  split
  · rename_i k
    split
    case isFalse => exact Kept.refl g
    rename_i h
    simp only [decide_eq_true_eq] at h
    obtain ⟨ty, x, y⟩ := g.isFree k
    subst h
    exact sayTyped g all y x (fun d w => .fvar w.1) _ _ hi
  split
  · rename_i k
    refine bound (hasRightLevels_is g _) fun b hb => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨known, count⟩ := hb h.1
    refine bound (withLevels_is g _ _ _) fun r hr => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i e
    simp only [decide_eq_true_eq] at e
    subst e
    obtain ⟨us, l, x⟩ := g.isConstant k
    obtain ⟨ci, ty, found, params, rfl, y⟩ := g.constants.type _ known
    refine sayTyped g all x (g.levelled (x := .term _) hr y l h.2) (fun d _ => ?_) _ _ hi
    rw [← params]
    exact .const found (by rw [count us l, params])
  split
  · rename_i k
    refine bound (isConstant_is g _ _) fun b hb => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i h
    obtain ⟨nz, x⟩ := hb h
    rw [(g.names.type nz).1] at x
    exact sayTyped g all (.nat k) x (fun d _ => .natLit (g.names.type nz).2) _ _ hi
  split
  · rename_i k
    refine bound (isConstant_is g _ _) fun b hb => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i h
    obtain ⟨nz, x⟩ := hb h
    obtain ⟨n, a, b⟩ := g.names.text nz
    rw [n] at x
    obtain ⟨e, y, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
    cases y with
    | text k' q => exact sayTyped g all (.text k q) x (fun d _ => .strLit a b) _ _ hi
    | _ => simp_all
  · exact Kept.refl g

/-! ### Types and functions -/

include wf g

theorem isType_kept (f r : W) : Keeps nm D env m (m.IsType f r) := by
  unfold Compiled.Diesis.Rules.Rules.IsType
  run g
  refine bound (reduced_is g _ _) fun s hs => ?_
  try run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  obtain ⟨u, l, x⟩ := g.isSort k
  have both (all : Bool) (h : says (fact m f) = if all then 3#32 else 4#32) : ∃ e, Ex (table m) nm (fact m f).Left e ∧ ∀ d, WS d e → ∃ s, Infer env (grade all) d e s ∧ Red env d s (.sort u) := by
    obtain ⟨e, t, a, b, i⟩ := g.ofTyped all h
    obtain ⟨t', c, q⟩ := hs t b (g.notZero x)
    cases c.one x
    exact ⟨e, a, fun d w => ⟨t, i d w, q d ((i d w).scoped wf w)⟩⟩
  split
  · rename_i h; obtain ⟨e, a, i⟩ := both true h
    exact sayType g true a l i _ _ (by decide)
  split
  · rename_i h; obtain ⟨e, a, i⟩ := both false h
    exact sayType g false a l i _ _ (by decide)
  · exact Kept.refl g

omit wf in
theorem weaken_kept (f : W) : Keeps nm D env m (m.Weaken f) := by
  unfold Compiled.Diesis.Rules.Rules.Weaken
  run g
  split
  · rename_i h; obtain ⟨e, t, a, b, i⟩ := g.ofTyped true h
    exact sayTyped g false a b (fun d w => weaken (i d w)) _ _ (by decide)
  split
  · rename_i h; obtain ⟨e, t, a, b, i⟩ := g.ofIsType true h
    exact sayType g false a b (fun d w => (i d w).imp fun s h => ⟨weaken h.1, h.2⟩) _ _ (by decide)
  · exact Kept.refl g

theorem beginSpine_kept (f r : W) : Keeps nm D env m (m.BeginSpine f r) := by
  unfold Compiled.Diesis.Rules.Rules.BeginSpine
  run g
  refine bound (reduced_is g _ _) fun s hs => ?_
  split
  · exact Kept.refl g
  rename_i nz
  have both (all : Bool) (h : says (fact m f) = if all then 3#32 else 4#32) (i : W) (hi : i = if all then 7#32 else 8#32) : Keeps nm D env m (m.Say i (fact m f).Left s 0#32) := by
    obtain ⟨e, t, a, b, i⟩ := g.ofTyped all h
    obtain ⟨t', c, q⟩ := hs t b nz
    refine say g _ _ _ _ fun _ => .spine (vs := []) all (by subst hi; rw [says_of]; cases all <;> decide) a c ?_ fun d w => ⟨t, i d w, ?_, fun h => ?_⟩
    · rw [number_of]; subst hi; cases all <;> exact .zero
    · rw [instantiateList_nil]; exact q d ((i d w).scoped wf w)
    · exact absurd (by rw [number_of]; subst hi; cases all <;> decide) h
  split
  · rename_i h; exact both true h _ rfl
  split
  · rename_i h; exact both false h _ rfl
  · exact Kept.refl g

/-! ### Spines -/

omit wf g in
theorem Last.few {k : Nat} {t : W} {vs : List Expr} (l : Last T nm k t vs) {e : Expr} (x : Ex T nm t e) : k ≤ e.getAppArgs.length := by
  induction l generalizing e with
  | zero => exact Nat.zero_le _
  | succ k' _ _ ih =>
    cases x with
    | app _ x _ => have := ih x; simp only [getAppArgs, List.length_append, List.length_singleton]; omega
    | _ => rcases k' with k' | k' <;> simp_all

omit wf in
/-- An application has fewer arguments than a number can count. -/
theorem Good.few {k : Nat} {t : W} {vs : List Expr} (l : Last (table m) nm k t vs) {e : Expr} (x : Ex (table m) nm t e) : k < 2 ^ 31 := by
  have := l.few x
  by_cases h : kind (node m t) = 5#32
  · have := (g.ok x).arguments h; omega
  · rw [x.noArguments h] at this; simp at this; omega

theorem nextArgument_kept (f t a s w : W) : Keeps nm D env m (m.NextArgument f t a s w) := by
  unfold Compiled.Diesis.Rules.Rules.NextArgument
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i few
  split
  case isFalse => exact Kept.refl g
  rename_i kp
  split
  case isFalse => exact Kept.refl g
  rename_i ka
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ka
  split
  case isFalse => exact Kept.refl g
  rename_i kt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
  refine bound (withValues_is g _ _ _ _) fun dom hdom => ?_
  refine bound (same_is g _ _ _) fun b hb => ?_
  cases b
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  obtain ⟨⟨_, nz, same⟩, _⟩ := hb rfl
  obtain ⟨e, pi, vs, xe, xp, l, i⟩ := g.ofSpine true k
  obtain ⟨v, tv, xv, xt, j⟩ := g.ofTyped true kt.1
  have small : (number (fact m f)).toNat < 2 ^ 24 := by
    have := g.few l xe; have := range32 (number (fact m f))
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
  have next : (number (fact m f) + 1#32).toNat = (number (fact m f)).toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  obtain ⟨p1, p2⟩ := fact_parts 7#32 (number (fact m f) + 1#32) (by decide) (.inl (by omega))
  cases xp with
  | pi _ xd xb =>
    rename_i ty body
    have xdom := g.closes hdom xd l nz
    refine say g _ _ _ _ fun _ => .spine true (vs := v :: vs) (by rw [says_of]; exact p1) (.app ka.1 (ka.2 ▸ xe) (kt.2 ▸ xv)) xb ?_ fun d q => ?_
    · rw [number_of, p2, next]; exact .succ (.inl ka.1) (kt.2 ▸ xv) (ka.2 ▸ l)
    · obtain ⟨t, i, r, _⟩ := i d q.1
      have wt := i.scoped wf q.1
      have j := j d q.2
      simp only [instantiateList] at r
      refine ⟨_, .app i r (fun _ => j) (fun _ => same _ _ xt xdom d (j.scoped wf q.2) (r.scoped wf wt).1), ?_, fun _ => ?_⟩
      · rw [instantiateList_cons]; exact .refl
      · rw [instantiateList_cons]
  | _ => simp_all

omit wf g in
/-- So many arguments, without a look at them. -/
theorem skips {d : Nat} : ∀ {n : Nat} {p b : Expr}, Pis n p b → ∀ {as : List Expr}, as.length = n → ∀ {e t : Expr} {ws : List Expr}, Infer env .io d e t → Red env d t (p.instantiateList ws) →
    ∃ t', Infer env .io d (mkAppN e as) t' ∧ Red env d t' (b.instantiateList (as.reverse ++ ws)) ∧ (n ≠ 0 → t' = b.instantiateList (as.reverse ++ ws)) ∧ (n = 0 → t' = t)
  | _, _, _, .zero, as, h, e, t, ws, i, r => by
    cases as with
    | nil => exact ⟨t, i, r, fun h => absurd rfl h, fun _ => rfl⟩
    | cons => simp at h
  | _, _, _, .succ (n := n) l, as, h, e, t, ws, i, r => by
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [instantiateList] at r
      have i' : Infer env .io d (.app e a) _ := .app (ta := .bvar 0) i r nofun nofun
      rw [← instantiateList_cons] at i'
      obtain ⟨t', p, q, u, z⟩ := skips l (as := as) (by simpa using h) i' .refl
      rw [List.reverse_cons, List.append_assoc]
      refine ⟨t', p, q, fun _ => ?_, nofun⟩
      by_cases n0 : n = 0
      · subst n0
        cases l
        cases as with
        | nil => exact z rfl
        | cons => simp at h
      · exact u n0

omit wf g in
theorem Last.append {n k : Nat} {t r : W} {as vs : List Expr} (h : Taken T n t r) (l : Last T nm n t as) (l' : Last T nm k r vs) : Last T nm (n + k) t (as ++ vs) := by
  induction h generalizing as with
  | zero => cases l; simpa using l'
  | @succ n _ _ _ _ ih =>
    cases l with
    | succ q x l => rw [Nat.add_right_comm]; exact .succ q x (ih l l')

omit wf in
theorem skipArguments_kept (f t c : W) : Keeps nm D env m (m.SkipArguments f t c) := by
  unfold Compiled.Diesis.Rules.Rules.SkipArguments
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  · exact Kept.refl g
  rename_i few
  refine bound (function_is g _ _) fun r hr => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  subst e
  obtain ⟨e, p, vs, xe, xp, l, i⟩ := g.ofSpine false k
  obtain ⟨many, taken⟩ := hr.resolve_left (g.notZero xe)
  have hc : c.toNat < 2 ^ 31 := by
    by_cases h : 0 < (argumentsOf (node m t)).toNat
    · have := (g.oneLess h).2.1; omega
    · omega
  refine bound (under_is g _ _ _ hc) fun b hb => ?_
  split
  · exact Kept.refl g
  rename_i nz
  obtain ⟨b, xb, pis⟩ := (hb.resolve_left nz).pis xp
  have small : (number (fact m f)).toNat + c.toNat ≤ 2 ^ 24 := by
    have := g.few l xe; have := range32 (number (fact m f)); have := range32 c; have := range32 (16777216#32 - number (fact m f))
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at few
    have e := BitVec.toNat_sub 16777216#32 (number (fact m f))
    rw [show (16777216#32).toNat = 16777216 from rfl] at e
    omega
  have next : (number (fact m f) + c).toNat = (number (fact m f)).toNat + c.toNat := by rw [BitVec.toNat_add]; omega
  obtain ⟨p1, p2⟩ := fact_parts 8#32 (number (fact m f) + c) (by decide) (.inl (by omega))
  obtain ⟨et, xt⟩ : ∃ et, Ex (table m) nm t et := by
    generalize c.toNat = n at taken
    cases taken with
    | zero => exact ⟨_, xe⟩
    | succ k5 _ => obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [← table_node, k5]; decide); exact ⟨e, x⟩
  obtain ⟨e', as, xe', la, rfl⟩ := taken.parts xt
  cases xe.one xe'
  refine say g _ _ _ _ fun _ => .spine false (vs := as ++ vs) (by rw [says_of]; exact p1) xt xb ?_ fun d w => ?_
  · rw [number_of, p2, next, Nat.add_comm]; exact Last.append taken la l
  · obtain ⟨t, i, r, z⟩ := i d (ws_app.1 w).1
    obtain ⟨t', i', r', z', y⟩ := skips pis (as := as.reverse) (by rw [List.length_reverse, la.length]) i r
    rw [List.reverse_reverse] at r' z'
    refine ⟨t', i', r', fun h => ?_⟩
    rw [number_of, p2] at h
    by_cases c0 : c.toNat = 0
    · have ce : c = 0#32 := BitVec.eq_of_toNat_eq (by simpa using c0)
      subst ce
      cases la
      cases pis
      rw [y rfl]; exact z (by simpa using h)
    · exact z' c0

omit wf in
theorem endSpine_kept (f w : W) : Keeps nm D env m (m.EndSpine f w) := by
  unfold Compiled.Diesis.Rules.Rules.EndSpine
  run g
  refine bound (withValues_is g _ _ _ _) fun r hr => ?_
  split
  · exact Kept.refl g
  rename_i nz
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at nz
  split
  case isFalse => exact Kept.refl g
  rename_i k
  simp only [Bool.or_eq_true, decide_eq_true_eq] at k
  have both (all : Bool) (h : says (fact m f) = if all then 7#32 else 8#32) (i : W) (hi : i = if all then 3#32 else 4#32) : Keeps nm D env m (m.Say i (fact m f).Left r 0#32) := by
    obtain ⟨e, p, vs, xe, xp, l, i⟩ := g.ofSpine all h
    refine sayTyped g all xe (g.closes hr xp l nz.2) (fun d w => ?_) _ _ (by subst hi; cases all <;> decide)
    obtain ⟨t, i, _, z⟩ := i d w
    exact z nz.1 ▸ i
  simp only [typed_is, Outcome.value_bind]
  rcases k with k | k
  · exact both true k _ (by rw [k]; rfl)
  · exact both false k _ (by rw [k]; rfl)
end Allegro
