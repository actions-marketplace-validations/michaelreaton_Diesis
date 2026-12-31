-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.OpenEqualities
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! A lambda equals a term that gives the same for a new variable. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-- One thing that is read, without a look at what follows. -/
theorem reading {α β : Type} {x : Outcome α} {v : α} {f : α → Outcome β} {q : β → Prop} (h : x = .value v) (k : (f v).ifReturns q) : (x.bind f).ifReturns q := by rw [h]; exact k

theorem branching {β : Type} {c : Prop} [Decidable c] {x y : Outcome β} {q : β → Prop} (h : c → x.ifReturns q) (k : ¬c → y.ifReturns q) : (if c then x else y).ifReturns q := by
  split
  · exact h (by assumption)
  · exact k (by assumption)

/-- Reads what comes next. -/
local macro "reads" g:ident : tactic => `(tactic|
  repeat first | refine reading (($g).term _) ?_ | refine reading (($g).fact _) ?_ | refine reading (kind_is _) ?_ | refine reading (says_is _) ?_ | refine reading (isTerm_is _) ?_ | refine reading (larger_is _ _) ?_)

variable (wf : EnvWF env) (g : Good nm D env m)
include g

/-- What is applied is neither a lambda nor a let. -/
theorem head_is (t : W) : (m.Head t).ifReturns fun r => ∀ e, Ex (table m) nm t e → 1 ≤ (kind (node m r)).toNat ∧ (kind (node m r)).toNat ≤ 11 → kind (node m r) ≠ 1#32 → kind (node m r) ≠ 6#32 → kind (node m r) ≠ 8#32 → e.ioNeutral = true := by
  unfold Compiled.Diesis.Rules.Rules.Head
  simp only [arguments_is g, Outcome.value_bind]
  refine Outcome.ifReturns_mono (function_is g _ _) fun r hr e x small n1 n6 n8 => ?_
  have nz : r ≠ 0#32 := by rintro rfl; rw [g.first] at small; exact absurd small (by decide)
  obtain ⟨_, taken⟩ := hr.resolve_left nz
  obtain ⟨f, as, y, l, rfl⟩ := taken.parts x
  have count : (argumentsOf (node m t)).toNat = (mkAppN f as.reverse).getAppArgs.length := by
    unfold argumentsOf
    split
    · rename_i k; exact ((g.ok x).arguments k).1
    · rename_i k; rw [x.noArguments k]; rfl
  have few := l.length
  rw [getAppArgs_mkAppN, List.length_append, List.length_reverse] at count
  unfold Expr.ioNeutral
  rw [getAppFn_mkAppN]
  cases y with
  | app k _ _ => simp only [getAppArgs, List.length_append, List.length_singleton] at count; omega
  | bvar k => exact absurd k n1
  | lam k _ _ => exact absurd k n6
  | letE k _ _ _ => exact absurd k n8
  | _ => rfl

include wf

theorem equalByEta_kept (l o f r dom vs wb ap bs bt wt ts : W) : Keeps nm D env m (m.EqualByEta l o f r dom vs wb ap bs bt wt ts) := by
  unfold Compiled.Diesis.Rules.Rules.EqualByEta
  reads g
  refine bound (head_is g _) fun hd neutral => ?_
  reads g
  extract_lets v1
  refine branching (fun kl => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at kl
  refine branching (fun kh => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun kf => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at kf
  obtain ⟨x, tx, xo, xt, i⟩ : ∃ x t, Ex (table m) nm o x ∧ Ex (table m) nm (fact m f).Right t ∧ ∀ d, WS d x → Infer env .io d x t := by
    rcases kf.1 with h | h
    · obtain ⟨e, t, a, b, i⟩ := g.ofTyped true h; rw [kf.2] at a; exact ⟨e, t, a, b, fun d w => weaken (i d w)⟩
    · obtain ⟨e, t, a, b, i⟩ := g.ofTyped false h; rw [kf.2] at a; exact ⟨e, t, a, b, i⟩
  refine bound (reduced_is g _ _) fun p hp => ?_
  reads g
  refine branching (fun kp => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨ty', B, xty', xB, xp⟩ := g.isPi kp
  obtain ⟨_, xp', red⟩ := hp _ xt (g.notZero xp)
  cases xp'.one xp
  obtain ⟨ty, b, xty, xb, xl⟩ := g.isLam kl.1
  refine bound (same_is g _ _ _) fun c hc => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine bound (isOneValue_is g _ _) fun c hv => ?_
  refine branching (fun e2 => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨v, xv, last, _, _⟩ := hv e2
  refine branching (fun kv => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kv
  obtain ⟨tv, xtv, xfv⟩ := g.isFree kv.1
  cases xv.one xfv
  rw [kv.2] at xtv
  cases xtv.one xty
  generalize (node m (node m vs).Second).First = F at *
  refine branching (fun kn => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at kn
  refine branching (fun ka => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ka
  have xa : Ex (table m) nm ap (.app x _) := .app ka.1 (ka.2.1 ▸ xo) (ka.2.2 ▸ xv)
  refine bound (withValues_is g _ _ _ _) fun q hq => ?_
  reads g
  refine bound (same_is g _ _ _) fun c hs => ?_
  refine branching (fun e3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun kb => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kb
  refine bound (withValues_is g _ _ _ _) fun z hz => ?_
  reads g
  refine bound (same_is g _ _ _) fun c ht => ?_
  refine branching (fun e4 => ?_) fun _ => Kept.refl g
  reads g
  have xq := g.closes hq xb last (hs e3).1.1
  have xz := g.closes hz xB last (ht e4).1.2.1
  rw [instantiateList_cons, instantiateList_nil] at xq xz
  obtain ⟨_, t, y, xt', j⟩ := g.ofTyped true kb.1
  rw [kb.2] at y
  cases y.one xq
  have ol := g.ok xl
  have oo := g.ok xo
  have op := g.ok xp
  have big := larger_nat ol.small oo.small
  rw [← kn.1] at big
  have small : F.toNat < 2 ^ 31 := by have := ol.small; have := oo.small; omega
  have wl : WS F.toNat (.lam ty b) := (ol.fresh _).2 (by omega)
  have wx : WS F.toNat x := (oo.fresh _).2 (by omega)
  have wp : WS F.toNat (.forallE ty' B) := (op.fresh _).2 (not_slt small op.small (by rw [kn.2]; decide))
  have wb : WS (F.toNat + 1) (b.instantiate1 (.fvar F.toNat ty)) := opened wl.1 wl.2
  have j := j _ wb
  refine sayEqual g xl xo fun d w w' => eta_equal wf wl wx (neutral x xo (of_decide_eq_true kh) kl.2.1 kl.2.2.1 kl.2.2.2) (i _ wx) (red _ ((i _ wx).scoped wf wx))
    ((hc e1).1.2.2 _ _ xty' xty _ wp.1 wl.1) ((hs e3).1.2.2 _ _ xq xa _ wb ⟨up wx, fresh wl.1⟩) j ((ht e4).1.2.2 _ _ xt' xz _ (j.scoped wf wb) (opened wl.1 wp.2)) ?_
  have := (ol.fresh d).1 w; have := (oo.fresh d).1 w'; omega
end Allegro
