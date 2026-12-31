-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Shapes
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! A text is a term whose name has only this text in it. -/

namespace Allegro
open Machine (At enc ask after)
variable {E : Env} {j : M} {nm : W → Name}

theorem tag_text {n : Name} {vs : List Machine.Val} (h : enc n = .con 1 vs) : ∃ p s, n = .str p s := by
  cases n with
  | str p s => exact ⟨p, s, rfl⟩
  | _ => injection h with q _; simp at q

theorem tag_nameless {n : Name} {vs : List Machine.Val} (h : enc n = .con 0 vs) : n = .anonymous := by
  cases n with
  | anonymous => rfl
  | _ => injection h with q _; simp at q

theorem addText_joined (h : Joined E j) (name : W) : (j.AddText name).ifReturns fun r => Joined E r.2 := by
  unfold Compiled.Diesis.Rules.Rules.AddText
  extract_lets v1 v2
  refine ask (fun k => ?_) fun _ => h
  simp only [Bool.and_eq_true] at k
  have rn := h.roomNames; have sn := h.sizeNames
  have := range32 name; have := range32 j._nameCount
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at k
  have nz : name ≠ 0#32 := by intro z; subst z; simp at k
  obtain ⟨n, at_⟩ := h.named name nz (by omega)
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (Machine.tag_is h.largo at_) fun t ⟨vs, et⟩ => ?_
  refine ask (fun e1 => ?_) fun _ => h
  subst e1
  obtain ⟨p, s, e⟩ := tag_text et
  subst e
  refine after (branchAt h at_ 0 (by decide) (by inside)) fun r hr => ?_
  refine after (Machine.tag_is h.largo (a := p) hr) fun t ⟨vs, et⟩ => ?_
  refine ask (fun e2 => ?_) fun _ => h
  subst e2
  cases tag_nameless et
  refine h.rule fun nm a => ?_
  have named : nm name = .str .anonymous s := Machine.enc_inj.mp ((a name nz (by omega)).same at_)
  exact addTerm (h.good nm a) _ _ _ _ _ _ _ (.lit (.strVal s)) (by decide) (by decide) (.inl rfl) (by decide) (fun T t _ k f _ _ => .text k (by rw [f]; exact named)) (fun _ _ => rfl)
    (by decide) (fun d => by simp [WS]) (fun _ _ _ => rfl) (fun q => absurd q (by decide))
end Allegro
