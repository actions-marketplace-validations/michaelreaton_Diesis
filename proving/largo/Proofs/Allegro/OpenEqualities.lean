-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Binders
import Allegro.Equalities
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules of equality for what stands under binders. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### In con-leche -/

theorem lams_deeper (wf : EnvWF env) {d d' : Nat} (h : d ≤ d') {a b : Expr} (r : DefEqLams env d a b) (wa : WS d a) (wb : WS d b) : DefEqLams env d' a b := by
  induction h with
  | refl => exact r
  | step h ih =>
    have := Depth.lams wf ih (Nat.le_refl _) (wa.mono h) (wb.mono h)
    rwa [shiftFrom_eq_self (wa.mono h).fvarsBelow, shiftFrom_eq_self (wb.mono h).fvarsBelow] at this

theorem forall_equal (wf : EnvWF env) {ty ty' b b' : Expr} {vs : List Expr} {F : Nat}
    (wl : WS F (.forallE ty b)) (wr : WS F (.forallE ty' b')) (wv : ∀ v ∈ vs, WS F v)
    (dom : DefEq env F (ty.instantiateList vs) (ty'.instantiateList vs))
    (body : DefEq env (F + 1) (b.instantiateList (.fvar F (ty'.instantiateList vs) :: vs)) (b'.instantiateList (.fvar F (ty'.instantiateList vs) :: vs)))
    {d : Nat} (h : F ≤ d) : DefEq env d ((Expr.forallE ty b).instantiateList vs) ((Expr.forallE ty' b').instantiateList vs) := by
  refine eq_deeper wf h ?_ (ws_values 0 wl wv) (ws_values 0 wr wv)
  simp only [instantiateList]
  rw [instantiateList_cons, instantiateList_cons] at body
  exact .forallE dom body

theorem lambda_equal (wf : EnvWF env) {ty ty' b b' : Expr} {vs : List Expr} {F : Nat}
    (wl : WS F (.lam ty b)) (wr : WS F (.lam ty' b')) (wv : ∀ v ∈ vs, WS F v)
    (dom : DefEq env F (ty.instantiateList vs) (ty'.instantiateList vs))
    (body : let x := b.instantiateList (.fvar F (ty'.instantiateList vs) :: vs); let y := b'.instantiateList (.fvar F (ty'.instantiateList vs) :: vs)
      DefEqLams env (F + 1) x y ∨ DefEq env (F + 1) x y ∧ ∃ t t', Infer env .full (F + 1) x t ∧ Infer env .full (F + 1) y t' ∧ DefEq env (F + 1) t t')
    {d : Nat} (h : F ≤ d) : DefEqLams env d ((Expr.lam ty b).instantiateList vs) ((Expr.lam ty' b').instantiateList vs) := by
  refine lams_deeper wf h ?_ (ws_values 0 wl wv) (ws_values 0 wr wv)
  simp only [instantiateList]
  simp only at body
  rw [instantiateList_cons, instantiateList_cons] at body
  rcases body with body | ⟨body, t, t', i, i', q⟩
  · exact .outer dom body
  · exact .inner dom body i i' q

theorem eta_equal (wf : EnvWF env) {ty b x tx ty' B t : Expr} {F : Nat} (wl : WS F (.lam ty b)) (wx : WS F x)
    (neutral : x.ioNeutral = true) (i : Infer env .io F x tx) (r : Red env F tx (.forallE ty' B)) (dom : DefEq env F ty' ty)
    (body : DefEq env (F + 1) (b.instantiate1 (.fvar F ty)) (.app x (.fvar F ty))) (j : Infer env .full (F + 1) (b.instantiate1 (.fvar F ty)) t)
    (types : DefEq env (F + 1) t (B.instantiate1 (.fvar F ty))) {d : Nat} (h : F ≤ d) : DefEq env d (.lam ty b) x :=
  eq_deeper wf h (.eta neutral i r dom body j types) wl wx

/-! ### The rules -/

variable (wf : EnvWF env) (g : Good nm D env m)
include wf g

theorem openEqual_kept (s : W) (ls : Bool) (lt rt st l wl r wr v : W) : Keeps nm D env m (m.OpenEqual s ls lt rt st l wl r wr v) := by
  unfold Compiled.Diesis.Rules.Rules.OpenEqual
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i kl
  split
  case isFalse => exact Kept.refl g
  rename_i kr
  obtain ⟨vs, xv, cl, len, _⟩ := g.isValues (.inl k)
  have last := xv.last
  rw [← len] at last
  obtain ⟨x, xl, _⟩ := g.isTerm (t := l) (of_decide_eq_true kl)
  obtain ⟨y, xr, _⟩ := g.isTerm (t := r) (of_decide_eq_true kr)
  refine bound (withValues_is g _ _ _ _) fun a ha => ?_
  refine bound (withValues_is g _ _ _ _) fun b hb => ?_
  refine bound (same_is g _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨⟨a0, b0, h⟩, _⟩ := hc e
  have xa := g.closes ha xl last a0
  have xb := g.closes hb xr last b0
  split
  case isFalse =>
    exact say g _ _ _ _ fun _ => .openEqual (by rw [says_of]; decide) xl xr xv fun d w w' u => h _ _ xa xb d (ws_values 0 w u) (ws_values 0 w' u)
  split
  · rename_i same; subst same
    exact say g _ _ _ _ fun _ => .openLambdas (by rw [says_of]; decide) xl xr xv fun d w w' u => .inl (by rw [xa.one xb]; exact .refl)
  split
  case isFalse => exact Kept.refl g
  rename_i kt
  split
  case isFalse => exact Kept.refl g
  rename_i kt'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kt'
  refine bound (same_is g _ _ _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨x', t, p, q, i⟩ := g.ofTyped true kt
  obtain ⟨y', t', p', q', i'⟩ := g.ofTyped true kt'.1
  rw [kt'.2.1] at p; rw [kt'.2.2] at p'
  cases p.one xa; cases p'.one xb
  refine say g _ _ _ _ fun _ => .openLambdas (by rw [says_of]; decide) xl xr xv fun d w w' u => .inr ?_
  have w := ws_values 0 w u
  have w' := ws_values 0 w' u
  exact ⟨h _ _ xa xb d w w', t, t', i d w, i' d w', (hc' e').1.2.2 _ _ q q' d ((i d w).scoped wf w) ((i' d w').scoped wf w')⟩

omit wf in
theorem Good.isPi {t : W} (k : kind (node m t) = 7#32) : ∃ ty b, Ex (table m) nm (node m t).First ty ∧ Ex (table m) nm (node m t).Second b ∧ Ex (table m) nm t (.forallE ty b) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | pi _ p q => exact ⟨_, _, p, q, .pi k p q⟩
  | _ => simp_all
omit wf in
theorem Good.isLam {t : W} (k : kind (node m t) = 6#32) : ∃ ty b, Ex (table m) nm (node m t).First ty ∧ Ex (table m) nm (node m t).Second b ∧ Ex (table m) nm t (.lam ty b) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | lam _ p q => exact ⟨_, _, p, q, .lam k p q⟩
  | _ => simp_all

theorem equalBinders_kept (f l r dom wl wr : W) : Keeps nm D env m (m.EqualBinders f l r dom wl wr) := by
  unfold Compiled.Diesis.Rules.Rules.EqualBinders
  run g
  have both (K : W) (h : says (fact m f) = 15#32 ∧ K = 7#32 ∨ says (fact m f) = 16#32 ∧ K = 6#32 ∨ K = 4294967295#32) : Keeps nm D env m
      (if kind (node m l) = K then
        (if decide (kind (node m r) = K) && (decide ((node m l).Second = (fact m f).Left) && decide ((node m r).Second = (fact m f).Right)) then
          (m.Binds (node m (fact m f).Subject) (node m r).First (larger (node m l).Fresh (node m r).Fresh) wr).bind fun b => if b then
            (m.WithValues wl (node m l).First (node m (fact m f).Subject).First (node m (node m (fact m f).Subject).First).Third).bind fun x =>
              (m.Same dom x (node m (node m (fact m f).Subject).Second).Second).bind fun b => if b then
                (if kind (node m (node m (fact m f).Subject).First) = 13#32 then m.Say 2#32 l r 0#32 else m.Say (fact m f).Info l r (node m (fact m f).Subject).First)
              else .value (0#32, m)
          else .value (0#32, m)
        else .value (0#32, m))
      else .value (0#32, m)) := by
    split
    case isFalse => exact Kept.refl g
    rename_i kl
    split
    case isFalse => exact Kept.refl g
    rename_i kr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at kr
    have hK : 1 ≤ K.toNat ∧ K.toNat ≤ 11 := by
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
      · decide
      · decide
      · have := kind_small (node m l); rw [kl] at this; exact absurd this (by decide)
    obtain ⟨_, _, ol⟩ := g.isTerm (t := l) (by rw [kl]; exact hK)
    obtain ⟨_, _, or⟩ := g.isTerm (t := r) (by rw [kr.1]; exact hK)
    have big := larger_nat ol.small or.small
    refine bound (binds_is g _ _ _ _ (by have := ol.small; have := or.small; omega)) fun b hb => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i e
    obtain ⟨ty, vs, n⟩ := hb e
    refine bound (withValues_is g _ _ _ _) fun x hx => ?_
    refine bound (same_is g _ _ _) fun c hc => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i e'
    obtain ⟨x0, _, same⟩ := (hc e').1
    have last := n.others.last
    rw [← n.length] at last
    generalize hF : (node m (node m (fact m f).Subject).Second).First = F at *
    have above (d : Nat) : F.toNat ≤ d ↔ ((node m l).Fresh.toNat ≤ d ∧ (node m r).Fresh.toNat ≤ d) ∧ ∀ v ∈ vs, WS d v := by
      have := n.above d; rw [hF, big] at this; rw [this, Nat.max_le]
    have wv := ((above F.toNat).1 (Nat.le_refl _)).2
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | rfl
    · obtain ⟨tl, bl, xt, xb, xl⟩ := g.isPi kl
      obtain ⟨tr, br, xt', xb', xr⟩ := g.isPi kr.1
      cases xt'.one n.domain
      have wsl : WS F.toNat _ := ((g.ok xl).fresh _).2 ((above _).1 (Nat.le_refl _)).1.1
      have wsr : WS F.toNat _ := ((g.ok xr).fresh _).2 ((above _).1 (Nat.le_refl _)).1.2
      obtain ⟨_, _, _, p, q, xv, i⟩ := g.ofOpenEqual h
      rw [← kr.2.1] at p; rw [← kr.2.2] at q
      cases p.one xb; cases q.one xb'; cases xv.one n.values
      have new := new_values wsr.1 wv
      have key : ∀ d, WS d (.forallE tl bl) → WS d (.forallE ty br) → (∀ v ∈ vs, WS d v) → DefEq env d ((Expr.forallE tl bl).instantiateList vs) ((Expr.forallE ty br).instantiateList vs) := fun d w w' u =>
        forall_equal wf wsl wsr wv (same _ _ (g.closes hx xt last x0) n.type F.toNat (ws_values 0 wsl.1 wv) (ws_values 0 wsr.1 wv)) (by have := i (F.toNat + 1) (up wsl.2) (up wsr.2) (hF ▸ new); rwa [hF] at this)
          ((above d).2 ⟨⟨((g.ok xl).fresh _).1 w, ((g.ok xr).fresh _).1 w'⟩, u⟩)
      split
      · rename_i z
        cases n.others with
        | nil _ => exact sayEqual g xl xr fun d w w' => by simpa only [instantiateList_nil] using key d w w' nofun
        | cons k _ _ => simp only [table_node] at k; rw [z] at k; exact absurd k (by decide)
      · exact say g _ _ _ _ fun _ => .openEqual h xl xr n.others key
    · obtain ⟨tl, bl, xt, xb, xl⟩ := g.isLam kl
      obtain ⟨tr, br, xt', xb', xr⟩ := g.isLam kr.1
      cases xt'.one n.domain
      have wsl : WS F.toNat _ := ((g.ok xl).fresh _).2 ((above _).1 (Nat.le_refl _)).1.1
      have wsr : WS F.toNat _ := ((g.ok xr).fresh _).2 ((above _).1 (Nat.le_refl _)).1.2
      obtain ⟨_, _, _, p, q, xv, i⟩ := g.ofOpenLambdas h
      rw [← kr.2.1] at p; rw [← kr.2.2] at q
      cases p.one xb; cases q.one xb'; cases xv.one n.values
      have new := new_values wsr.1 wv
      have key : ∀ d, WS d (.lam tl bl) → WS d (.lam ty br) → (∀ v ∈ vs, WS d v) → DefEqLams env d ((Expr.lam tl bl).instantiateList vs) ((Expr.lam ty br).instantiateList vs) := fun d w w' u =>
        lambda_equal wf wsl wsr wv (same _ _ (g.closes hx xt last x0) n.type F.toNat (ws_values 0 wsl.1 wv) (ws_values 0 wsr.1 wv)) (by have := i (F.toNat + 1) (up wsl.2) (up wsr.2) (hF ▸ new); rwa [hF] at this)
          ((above d).2 ⟨⟨((g.ok xl).fresh _).1 w, ((g.ok xr).fresh _).1 w'⟩, u⟩)
      split
      · rename_i z
        cases n.others with
        | nil _ => exact sayEqual g xl xr fun d w w' => by have := key d w w' nofun; rw [instantiateList_nil, instantiateList_nil] at this; exact .lams this
        | cons k _ _ => simp only [table_node] at k; rw [z] at k; exact absurd k (by decide)
      · exact say g _ _ _ _ fun _ => .openLambdas h xl xr n.others fun d w w' u => .inl (key d w w' u)
    · exact absurd hK.2 (by decide)
  split
  · rename_i h; exact both 7#32 (.inl ⟨h, rfl⟩)
  split
  · rename_i h; exact both 6#32 (.inr (.inl ⟨h, rfl⟩))
  · exact both 4294967295#32 (.inr (.inr rfl))
end Allegro
