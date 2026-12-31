-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Transport
open ConLeche ConLeche.Rules

transport ConLeche.pureOps ConLeche.Model.WhnfCoreClaim ConLeche.Model.WhnfClaim ConLeche.Model.DefEqClaim
  ConLeche.Model.InferClaim ConLeche.Model.InferClaimIO

namespace Judged.ConLeche
variable (J : Judge) {cfg : CoreConfig} {eager : Bool} {env : Env}

theorem ensureSortCore_eq (env : Env) (d : Nat) (e : Expr) :
    ensureSortCore J cfg eager env d e = (do
      let w ← whnf J cfg eager env d e
      match w with | .sort u => pure u | _ => throw (.invalid "expected a sort")) := rfl

theorem ensureSortCore_inv {d : Nat} {t : Expr} {u : Level}
    (h : ensureSortCore J cfg eager env d t = .ok u) : whnf J cfg eager env d t = .ok (.sort u) := by
  rw [ensureSortCore_eq] at h
  cases e : whnf J cfg eager env d t with
  | error x => rw [e] at h; exact nomatch h
  | ok w =>
    rw [e] at h
    cases w with
    | sort v => exact congrArg (fun x => Except.ok (Expr.sort x)) (Except.ok.inj h)
    | _ => exact nomatch h

theorem inferTypeCore_fvarLeaves (wf : EnvWF env) {d : Nat} {e t : Expr}
    (h : inferTypeCore J cfg eager env d e = .ok t) (hw : Expr.WScoped d e) :
    ∀ l ∈ t.fvarLeaves, l ∈ e.fvarLeaves := (J.infer_scoped wf h hw).2.2
theorem inferTypeCore_WScoped (wf : EnvWF env) {d : Nat} {e t : Expr}
    (h : inferTypeCore J cfg eager env d e = .ok t) (hw : Expr.WScoped d e) :
    Expr.WScoped d t := (J.infer_scoped wf h hw).1
theorem inferTypeCore_looseBVars (wf : EnvWF env) {d : Nat} {e t : Expr}
    (h : inferTypeCore J cfg eager env d e = .ok t) (hw : Expr.WScoped d e)
    (hb : e.looseBVarsBounded 0 = true) (hl : e.LeavesBounded) :
    t.looseBVarsBounded 0 = true := (J.infer_scoped wf h hw).2.1 hb hl
theorem whnf_WScoped (wf : EnvWF env) {d : Nat} {e e' : Expr}
    (h : whnf J cfg eager env d e = .ok e') (hw : Expr.WScoped d e) : Expr.WScoped d e' :=
  (J.whnf_scoped wf h).1 hw
theorem whnf_looseBVars (wf : EnvWF env) {d : Nat} {e e' : Expr}
    (h : whnf J cfg eager env d e = .ok e') (hb : e.looseBVarsBounded 0 = true) :
    e'.looseBVarsBounded 0 = true := (J.whnf_scoped wf h).2.1 hb
theorem whnf_fvarLeaves (wf : EnvWF env) {d : Nat} {e e' : Expr}
    (h : whnf J cfg eager env d e = .ok e') : ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves :=
  (J.whnf_scoped wf h).2.2

namespace Rules
theorem inferTypeCore_bridge {lim : Nat} {env : Env} {d : Nat} {e t : Expr}
    (h : inferTypeCore J (.verified lim) false env d e = .ok t) : Infer env .full d e t :=
  J.infer_derived h
theorem isDefEqCore_bridge {lim : Nat} {env : Env} {d : Nat} {a b : Expr}
    (h : isDefEqCore J (.verified lim) false env d a b = .ok true) : DefEq env d a b :=
  J.equal_derived h
theorem bridgeAt {lim : Nat} (env : Env) (eager : Bool) :
    (WhnfCoreBridge env fun c d e => whnfCore J (.verified lim) eager env d e c) ∧
      WhnfBridge env (whnf J (.verified lim) eager env) ∧
        DefEqBridge env (isDefEqCore J (.verified lim) eager env) ∧
          InferBridge env (inferTypeCore J (.verified lim) eager env) ∧
            InferIOBridge env (inferTypeIO J (.verified lim) eager env) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c d e e' h; exact nomatch h
  · intro d e e' h; exact J.whnf_derived h
  · intro d a b h; exact J.equal_derived h
  · intro d e t h; exact J.infer_derived h
  · intro d e t h; exact nomatch h
theorem inferTypeCore_const_inv_full {eager : Bool} {env : Env} {cfg : CoreConfig} {d : Nat} {n : Name}
    {us : List Level} {t : Expr} (h : inferTypeCore J cfg eager env d (.const n us) = .ok t) :
    ∃ ci, env.find? n = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
      t = Expr.instantiateLevelParams ci.toConstantVal.levelParams us ci.toConstantVal.type := by
  cases J.infer_derived h with
  | const hf hus => exact ⟨_, hf, hus, rfl⟩
theorem inferTypeCore_fvar_inv {eager : Bool} {env : Env} {cfg : CoreConfig} {d idx : Nat} {ty t : Expr}
    (h : inferTypeCore J cfg eager env d (.fvar idx ty) = .ok t) : idx < d ∧ t = ty := by
  cases J.infer_derived h with
  | fvar lt => exact ⟨lt, rfl⟩
end Rules

namespace Model.Rules
open _root_.ConLeche.Model _root_.ConLeche.Model.Rules
universe w
theorem checkSoundAtP5 {lim : Nat} {V : Type w} [SetTheory V] {env : Env} {φ : Name → Nat} (m : EnvModel V env) (h : RulesInputs m φ) :
    Judged.ConLeche.Model.WhnfCoreClaim J lim env m.M φ ∧ Judged.ConLeche.Model.WhnfClaim J lim env m.M φ ∧
      Judged.ConLeche.Model.DefEqClaim J lim env m.M φ ∧ Judged.ConLeche.Model.InferClaim J lim env m.M φ ∧
      Judged.ConLeche.Model.InferClaimIO J lim env m.M φ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d e e' hrun; exact nomatch hrun
  · intro d e e' hrun hf σ hσ hg hne
    exact (red_sound m h (J.whnf_derived hrun) hf).2.2 σ hσ hg hne
  · intro d a b hrun hfa hfb σ hσa hσb hga hgb hna hnb
    exact defeq_sound m h (J.equal_derived hrun) hfa hfb σ hσa hσb hga hgb hna hnb
  · intro d e t hrun hf σ hσ
    exact (infer_sound m h (J.infer_derived hrun) hf).2.2 σ hσ
  · intro d e t hrun; exact nomatch hrun
end Model.Rules
end Judged.ConLeche
