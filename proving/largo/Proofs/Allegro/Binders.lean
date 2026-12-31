-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Types
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules for types of what stands under binders. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

variable (wf : EnvWF env) (g : Good nm D env m)
include wf g

/-! ### Under binders -/

omit wf in
theorem openTyped_kept (f t wt ty wty v : W) : Keeps nm D env m (m.OpenTyped f t wt ty wty v) := by
  unfold Compiled.Diesis.Rules.Rules.OpenTyped
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  obtain ⟨vs, xv, cl, len, _⟩ := g.isValues (.inl k)
  have l := xv.last
  rw [← len] at l
  refine bound (withValues_is g _ _ _ _) fun a ha => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  refine bound (withValues_is g _ _ _ _) fun b hb => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  have both (all : Bool) (h : says (fact m f) = if all then 3#32 else 4#32) (i : W) (hi : i = if all then 11#32 else 12#32) : Keeps nm D env m (m.Say i t ty v) := by
    obtain ⟨x, y, xa, xb, j⟩ := g.ofTyped all h
    rw [← e.1] at xa; rw [← e'] at xb
    obtain ⟨x, xx, rfl⟩ := g.opens ha xa l
    obtain ⟨y, xy, rfl⟩ := g.opens hb xb l
    exact say g _ _ _ _ fun _ => .openTyped all (by subst hi; rw [says_of]; cases all <;> decide) xx xy xv fun d w wv => j d (ws_values 0 w wv)
  split
  · rename_i h; exact both true h _ rfl
  split
  · rename_i h; exact both false h _ rfl
  · exact Kept.refl g

omit wf in
theorem openType_kept (f t w v : W) : Keeps nm D env m (m.OpenType f t w v) := by
  unfold Compiled.Diesis.Rules.Rules.OpenType
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨vs, xv, cl, len, _⟩ := g.isValues (.inl k.1)
  have l := xv.last
  rw [← len] at l
  refine bound (withValues_is g _ _ _ _) fun a ha => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  have both (all : Bool) (h : says (fact m f) = if all then 5#32 else 6#32) (i : W) (hi : i = if all then 13#32 else 14#32) : Keeps nm D env m (m.Say i t (fact m f).Right v) := by
    obtain ⟨x, u, xa, xb, j⟩ := g.ofIsType all h
    rw [← e] at xa
    obtain ⟨x, xx, rfl⟩ := g.opens ha xa l
    exact say g _ _ _ _ fun _ => .openType all (by subst hi; rw [says_of]; cases all <;> decide) xx xb xv fun d w wv => j d (ws_values 0 w wv)
  split
  · rename_i h; exact both true h _ rfl
  split
  · rename_i h; exact both false h _ rfl
  · exact Kept.refl g

/-- The last value of a list is a new variable for this binder. -/
structure New (nm : W → Name) (m : M) (v domain fresh : W) (ty : Expr) (vs : List Expr) : Prop where
  kinds : kind (node m (node m v).First) = 12#32 ∨ kind (node m (node m v).First) = 13#32
  others : Vals (table m) nm (node m v).First vs
  values : Vals (table m) nm v (.fvar (node m (node m v).Second).First.toNat (ty.instantiateList vs) :: vs)
  type : Ex (table m) nm (node m (node m v).Second).Second (ty.instantiateList vs)
  domain : Ex (table m) nm domain ty
  closed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true
  length : (node m (node m v).First).Third.toNat = vs.length
  few : vs.length < 2 ^ 31
  small : (node m (node m v).Second).First.toNat < 2 ^ 31
  above : ∀ d, (node m (node m v).Second).First.toNat ≤ d ↔ fresh.toNat ≤ d ∧ ∀ v ∈ vs, WS d v

omit wf in
theorem binds_is (v domain fresh w : W) (hf : fresh.toNat < 2 ^ 31) : (m.Binds (node m v) domain fresh w).ifReturns fun b => b = true → ∃ ty vs, New nm m v domain fresh ty vs := by
  unfold Compiled.Diesis.Rules.Rules.Binds
  run g
  split
  case isFalse => exact nofun
  rename_i k
  split
  case isFalse => exact nofun
  rename_i kf
  split
  case isFalse => exact nofun
  rename_i ko
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ko
  split
  case isFalse => exact nofun
  rename_i e
  refine bound (withValues_is g _ _ _ _) fun r hr => ?_
  simp only [Outcome.value_ifReturns, decide_eq_true_eq]
  rintro rfl
  obtain ⟨vs, xv, cl, len, few, sf, wv⟩ := g.isValues ko
  have l := xv.last
  rw [← len] at l
  obtain ⟨t, xt, xf⟩ := g.isFree kf
  obtain ⟨ty, xty, rfl⟩ := g.opens hr xt l
  refine ⟨ty, vs, ko, xv, .cons k xv xf, xt, xty, cl, len, few, by rw [e, larger_nat hf sf]; omega, fun d => ?_⟩
  rw [e, larger_nat hf sf, wv d]; omega

theorem lambdaTyped_kept (f l t dom w : W) : Keeps nm D env m (m.LambdaTyped f l t dom w) := by
  unfold Compiled.Diesis.Rules.Rules.LambdaTyped
  run g
  have both (all : Bool) (h : says (fact m f) = if all then 11#32 else 12#32) (kl : kind (node m l) = 6#32) (kt : kind (node m t) = 7#32)
      (e : (node m l).Second = (fact m f).Left ∧ (node m t).Second = (fact m f).Right ∧ (node m t).First = (node m l).First) (ty : Expr) (vs : List Expr)
      (n : New nm m (fact m f).Subject (node m l).First (node m l).Fresh ty vs) (hf : ¬(node m (node m (fact m f).Subject).Second).First.slt (node m t).Fresh = true)
      (hd : all = true → says (fact m dom) = 5#32 ∧ (fact m dom).Left = (node m (node m (fact m f).Subject).Second).Second)
      (hl : ¬(node m (node m (fact m f).Subject).First).Third.slt (loose (node m t)) = true) :
      Keeps nm D env m (if kind (node m (node m (fact m f).Subject).First) = 13#32 then m.Say (if all then 3#32 else 4#32) l t 0#32 else m.Say (fact m f).Info l t (node m (fact m f).Subject).First) := by
    obtain ⟨b, r, vs', xb, xr, xv, i⟩ := g.ofOpenTyped all h
    cases xv.one n.values
    have xl : Ex (table m) nm l (.lam ty b) := .lam kl n.domain (e.1 ▸ xb)
    have xt : Ex (table m) nm t (.forallE ty r) := .pi kt (e.2.2 ▸ n.domain) (e.2.1 ▸ xr)
    have ol := g.ok xl
    have ot := g.ok xt
    generalize hF : (node m (node m (fact m f).Subject).Second).First = F at *
    have small : F.toNat < 2 ^ 31 := hF ▸ n.small
    have wl : WS F.toNat (.lam ty b) := (ol.fresh _).2 ((n.above _).1 (hF ▸ Nat.le_refl _)).1
    have wv := ((n.above F.toNat).1 (hF ▸ Nat.le_refl _)).2
    have wt : WS F.toNat (.forallE ty r) := (ot.fresh _).2 (not_slt small ot.small hf)
    have new := new_values wl.1 wv
    have key : ∀ d, WS d (.lam ty b) → (∀ v ∈ vs, WS d v) → Infer env (grade all) d ((Expr.lam ty b).instantiateList vs) ((Expr.forallE ty r).instantiateList vs) := fun d w w' => by
      refine lambda_typed wf wl wt wv n.closed (ot.loose _ ?_) (fun ha => ?_) (hF ▸ i _ (up wl.2) (hF ▸ new)) (hF ▸ (n.above d).2 ⟨(ol.fresh _).1 w, w'⟩)
      · rw [← n.length]; refine not_slt ?_ ?_ hl
        · rw [n.length]; exact n.few
        · have := ot.few; omega
      · obtain ⟨p, q⟩ := hd ha
        obtain ⟨x, u, xa, _, j⟩ := g.ofIsType true p
        rw [q] at xa; cases xa.one n.type
        obtain ⟨s, i, r⟩ := j F.toNat (ws_values 0 wl.1 wv)
        exact ⟨s, u, i, r⟩
    split
    · rename_i z
      cases n.others with
      | nil _ => exact sayTyped g all xl xt (fun d w => by simpa only [instantiateList_nil] using key d w nofun) _ _ (by cases all <;> decide)
      | cons k _ _ => simp only [table_node] at k; rw [z] at k; exact absurd k (by decide)
    · exact say g _ _ _ _ fun _ => .openTyped all h xl xt n.others key
  have rest (all : Bool) (h : says (fact m f) = if all then 11#32 else 12#32) (kl : kind (node m l) = 6#32) (kt : kind (node m t) = 7#32)
      (e : (node m l).Second = (fact m f).Left ∧ (node m t).Second = (fact m f).Right ∧ (node m t).First = (node m l).First) (next : Outcome (W × M))
      (hn : ∀ ty vs, New nm m (fact m f).Subject (node m l).First (node m l).Fresh ty vs → ¬(node m (node m (fact m f).Subject).Second).First.slt (node m t).Fresh = true → next.ifReturns fun r => Kept nm D env m r.2) :
      Keeps nm D env m ((m.Binds (node m (fact m f).Subject) (node m l).First (node m l).Fresh w).bind fun b => if b then (if (node m (node m (fact m f).Subject).Second).First.slt (node m t).Fresh then .value (0#32, m) else next) else .value (0#32, m)) := by
    obtain ⟨_, _, ol⟩ := g.isTerm (t := l) (by rw [kl]; decide)
    refine bound (binds_is g _ _ _ _ ol.small) fun b hb => ?_
    cases b
    · exact Kept.refl g
    obtain ⟨ty, vs, n⟩ := hb rfl
    rw [ite_eq_left rfl]
    split
    · exact Kept.refl g
    · rename_i hf; exact hn ty vs n hf
  split
  · rename_i h
    split
    case isFalse => exact Kept.refl g
    rename_i kl
    split
    case isFalse => exact Kept.refl g
    rename_i kt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
    have h : says (fact m f) = 11#32 := of_decide_eq_true h
    refine rest true h kl kt.1 kt.2 _ fun ty vs n hf => ?_
    refine bound (isTypeFact_is g _ _ _) fun b hb => ?_
    cases b
    · exact Kept.refl g
    rw [ite_eq_left rfl]
    split
    · exact Kept.refl g
    rename_i hl
    simp only [typed_is, Outcome.value_bind, h]
    exact both true h kl kt.1 kt.2 ty vs n hf (fun _ => hb rfl) hl
  split
  case isFalse => exact Kept.refl g
  rename_i no h
  split
  case isFalse => exact Kept.refl g
  rename_i kl
  split
  case isFalse => exact Kept.refl g
  rename_i kt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
  refine rest false h kl kt.1 kt.2 _ fun ty vs n hf => ?_
  split
  · exact Kept.refl g
  rename_i hl
  simp only [typed_is, Outcome.value_bind, h]
  exact both false h kl kt.1 kt.2 ty vs n hf nofun hl

theorem forAllTyped_kept (f t dom w lv s : W) : Keeps nm D env m (m.ForAllTyped f t dom w lv s) := by
  unfold Compiled.Diesis.Rules.Rules.ForAllTyped
  run g
  have both (all : Bool) (h : says (fact m f) = if all then 13#32 else 14#32) (kl : kind (node m t) = 7#32) (e : (node m t).Second = (fact m f).Left) :
      Keeps nm D env m ((m.Binds (node m (fact m f).Subject) (node m t).First (node m t).Fresh w).bind fun b => if b then
        ((m.IsTypeFact dom (if all then 5#32 else 6#32) (node m (node m (fact m f).Subject).Second).Second).bind fun b => if b then
          (if kind (node m lv) = 19#32 then
            (if decide ((node m lv).First = (fact m dom).Right) && decide ((node m lv).Second = (fact m f).Right) then
              (if kind (node m (node m (fact m f).Subject).First) = 13#32 then
                (if decide (kind (node m s) = 3#32) && decide ((node m s).First = lv) then m.Say (if all then 3#32 else 4#32) t s 0#32 else .value (0#32, m))
              else m.Say (fact m f).Info t lv (node m (fact m f).Subject).First)
            else .value (0#32, m))
          else .value (0#32, m))
        else .value (0#32, m))
      else .value (0#32, m)) := by
    obtain ⟨_, _, ol⟩ := g.isTerm (t := t) (by rw [kl]; decide)
    refine bound (binds_is g _ _ _ _ ol.small) fun b hb => ?_
    cases b
    · exact Kept.refl g
    obtain ⟨ty, vs, n⟩ := hb rfl
    rw [ite_eq_left rfl]
    refine bound (isTypeFact_is g _ _ _) fun b hb => ?_
    cases b
    · exact Kept.refl g
    rw [ite_eq_left rfl]
    split
    case isFalse => exact Kept.refl g
    rename_i ki
    split
    case isFalse => exact Kept.refl g
    rename_i kr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at kr
    obtain ⟨b, v, vs', xb, xr, xv, i⟩ := g.ofOpenType all h
    cases xv.one n.values
    have xl : Ex (table m) nm t (.forallE ty b) := .pi kl n.domain (e ▸ xb)
    have ol := g.ok xl
    obtain ⟨p, q⟩ := hb rfl
    obtain ⟨x, u, xa, xu, j⟩ := g.ofIsType all p
    rw [q] at xa; cases xa.one n.type
    have xs : Lv (table m) nm lv (.imax u v) := .imax ki (kr.1 ▸ xu) (kr.2 ▸ xr)
    generalize hF : (node m (node m (fact m f).Subject).Second).First = F at *
    have wl : WS F.toNat (.forallE ty b) := (ol.fresh _).2 ((n.above _).1 (hF ▸ Nat.le_refl _)).1
    have wv := ((n.above F.toNat).1 (hF ▸ Nat.le_refl _)).2
    have new := new_values wl.1 wv
    have key : ∀ d, WS d (.forallE ty b) → (∀ v ∈ vs, WS d v) → Infer env (grade all) d ((Expr.forallE ty b).instantiateList vs) (.sort (.imax u v)) := fun d w w' =>
      forall_typed wf wl wv (j F.toNat (ws_values 0 wl.1 wv)) (hF ▸ i _ (up wl.2) (hF ▸ new)) (hF ▸ (n.above d).2 ⟨(ol.fresh _).1 w, w'⟩)
    split
    · rename_i z
      split
      case isFalse => exact Kept.refl g
      rename_i ks
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ks
      cases n.others with
      | nil _ => exact sayTyped g all xl (.sort ks.1 (ks.2 ▸ xs)) (fun d w => by simpa only [instantiateList_nil] using key d w nofun) _ _ (by cases all <;> decide)
      | cons k _ _ => simp only [table_node] at k; rw [z] at k; exact absurd k (by decide)
    · exact say g _ _ _ _ fun _ => .openType all h xl xs n.others fun d w w' => ⟨_, key d w w', .refl⟩
  split
  · rename_i h
    have h : says (fact m f) = 13#32 := of_decide_eq_true h
    split
    case isFalse => exact Kept.refl g
    rename_i kt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
    have := both true h kt.1 kt.2
    simpa only [typed_is, Outcome.value_bind, h, decide_true, ite_true] using this
  split
  case isFalse => exact Kept.refl g
  rename_i no h
  split
  case isFalse => exact Kept.refl g
  rename_i kt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
  simp only [typed_is, Outcome.value_bind, h]
  exact both false h kt.1 kt.2

theorem letTyped_kept (t dom v s vs w b : W) : Keeps nm D env m (m.LetTyped t dom v s vs w b) := by
  unfold Compiled.Diesis.Rules.Rules.LetTyped
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  refine bound (isOneValue_is g _ _) fun b' hb => ?_
  cases b'
  · exact Kept.refl g
  rw [ite_eq_left rfl]
  obtain ⟨x, xx, l, _, _⟩ := hb rfl
  split
  case isFalse => exact Kept.refl g
  rename_i kb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at kb
  refine bound (withValues_is g _ _ _ _) fun r hr => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨_, xt, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases xt with
  | @letE _ ty v' b' _ xty xv xb =>
    cases xv.one xx
    have both (all : Bool) (h : says (fact m b) = if all then 3#32 else 4#32)
        (hd : all = true → ∀ d, WS d ty → WS d x → (∃ s u, Infer env .full d ty s ∧ Red env d s (.sort u)) ∧ ∃ tv, Infer env .full d x tv ∧ DefEq env d tv ty) :
        Keeps nm D env m (m.Say (fact m b).Info t (fact m b).Right 0#32) := by
      obtain ⟨y, r, xy, xr, i⟩ := g.ofTyped all h
      rw [← e] at xy
      cases xy.one (g.closes hr xb l (e ▸ kb.2))
      refine sayTyped g all (.letE k xty xx xb) xr (fun d q => ?_) _ _ h
      have body := i d (by
        rw [instantiateList_cons, instantiateList_nil]; exact WS.instantiate1_gen q.2.1 0 q.2.2)
      rw [instantiateList_cons, instantiateList_nil] at body
      cases all with
      | false => exact .letE (s := .bvar 0) (u := .zero) (tv := .bvar 0) nofun nofun nofun nofun body
      | true =>
        obtain ⟨⟨s, u, i, r⟩, tv, j, q⟩ := hd rfl d q.1 q.2.1
        exact .letE (fun _ => i) (fun _ => r) (fun _ => j) (fun _ => q) body
    split
    case isFalse =>
      rename_i no
      exact both false (kb.1.resolve_left no) nofun
    rename_i h
    refine bound (isTypeFact_is g _ _ _) fun b hb => ?_
    cases b
    · exact Kept.refl g
    rw [ite_eq_left rfl]
    split
    case isFalse => exact Kept.refl g
    rename_i kv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at kv
    refine bound (same_is g _ _ _) fun b hs => ?_
    cases b
    · exact Kept.refl g
    rw [ite_eq_left rfl]
    refine both true h fun _ d wt wv => ?_
    obtain ⟨p, q⟩ := hb rfl
    obtain ⟨a, u, xa, _, i⟩ := g.ofIsType true p
    rw [q] at xa; cases xa.one xty
    obtain ⟨a, tv, xa, xtv, j⟩ := g.ofTyped true kv.1
    rw [kv.2] at xa; cases xa.one xx
    obtain ⟨s, i, r⟩ := i d wt
    exact ⟨⟨s, u, i, r⟩, tv, j d wv, (hs rfl).1.2.2 _ _ xtv xty d ((j d wv).scoped wf wv) wt⟩
  | _ => simp_all
end Allegro
