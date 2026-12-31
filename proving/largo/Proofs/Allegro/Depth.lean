-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

module
public import ConLeche.Rules.Rel
public import Allegro.Keeps
import all ConLeche.Verify.Deep
import all ConLeche.Verify.Shift
import all ConLeche.Verify.InstSpine
import all ConLeche.Verify.IotaReduct
import all ConLeche.Verify.PropRead
import all ConLeche.Verify.InferLemmas
import all ConLeche.Verify.InferLeaves
import all ConLeche.Verify.Abstract
import all ConLeche.Verify.StrLitExpr
import all ConLeche.Verify.ByteLitExpr
public section
/-!
# The depth of a derivation does not matter

A derivation at depth `d` is one at depth `d + 1` with a gap opened at any `p ≤ d` in the numbers of the variables.
For terms whose variables are below `d` the gap at `d` changes nothing, so a fact found at one depth holds at every deeper one.
-/
open ConLeche ConLeche.Rules ConLeche.Expr
namespace Depth
variable {env : Env}

/-- con-leche's `WScoped`, by recursion on the term, so that its parts can be taken by projection. -/
def WS : Nat → Expr → Prop
  | d, .fvar i ty => i < d ∧ WS i ty
  | d, .app f a => WS d f ∧ WS d a
  | d, .lam ty b | d, .forallE ty b => WS d ty ∧ WS d b
  | d, .letE ty v b => WS d ty ∧ WS d v ∧ WS d b
  | d, .proj _ _ e => WS d e
  | _, .bvar _ | _, .sort _ | _, .const .. | _, .lit _ => True
theorem ws : ∀ {e : Expr} {d : Nat}, WScoped d e ↔ WS d e := by
  intro e; induction e <;> intro d <;> simp_all [WScoped, WS]
namespace WS
theorem mono {e : Expr} {d d' : Nat} (h : d ≤ d') (w : WS d e) : WS d' e := ws.1 (WScoped.mono h (ws.2 w))
theorem fvarsBelow {e : Expr} {d : Nat} (w : WS d e) : Expr.fvarsBelow d e := (ws.2 w).fvarsBelow
theorem of_not_hasFvar {e : Expr} {d : Nat} (h : e.hasFvar = false) : WS d e := ws.1 (WScoped.of_not_hasFvar h)
theorem of_wscopedB {e : Expr} {d : Nat} (h : e.wscopedB d = true) : WS d e := ws.1 (WScoped.of_wscopedB h)
theorem instantiate1 {d : Nat} {ty : Expr} (h : WS d ty) {e : Expr} (k : Nat) (w : WS d e) : WS (d + 1) (e.instantiate1 (.fvar d ty) k) :=
  ws.1 (WScoped.instantiate1 (ws.2 h) k (ws.2 w))
theorem instantiate1_gen {d : Nat} {v : Expr} (h : WS d v) {e : Expr} (k : Nat) (w : WS d e) : WS d (e.instantiate1 v k) :=
  ws.1 (WScoped.instantiate1_gen (ws.2 h) k (ws.2 w))
theorem abstract1 {d : Nat} {e : Expr} (k : Nat) (w : WS (d + 1) e) : WS d (e.abstract1 d k) := ws.1 (WScoped.abstract1 k (ws.2 w))
theorem getAppArgs {d : Nat} {e : Expr} (w : WS d e) (x : Expr) (h : x ∈ e.getAppArgs) : WS d x := ws.1 ((ws.2 w).getAppArgs x h)
end WS
theorem residual {d : Nat} {as : List Expr} {t r : Expr} (h : ConLeche.piResidual t as = some r) (w : WS d t) (wa : ∀ x ∈ as, WS d x) : WS d r :=
  ws.1 (piResidual_WScoped h (ws.2 w) fun x hx => ws.2 (wa x hx))
theorem comparands {d : Nat} (rl : RecRule) (cnP : Nat) (lps : List Name) (us : List Level) (cl : List Name) (args : List Expr) (mI : Nat)
    (w : ∀ x ∈ args, WS d x) (hp : ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.hasFvar = false) :
    ∀ x ∈ (recFireComparands rl cnP lps us cl args mI).2, WS d x := fun x hx =>
  ws.1 (recFireComparands_snd_WScoped rl lps us cl args mI (fun x hx => ws.2 (w x hx)) hp x hx)
theorem shape (wf : EnvWF env) {d : Nat} {w t : Expr} {n : Nat} (h : WS d w) (e : unitLikeShape env w = some (t, n)) : WS d t :=
  ws.1 (unitLikeShape_WScoped wf (ws.2 h) e)
theorem contained {p d : Nat} {a b : Expr} (h : p ≤ d) (wa : WS d a) (wb : WS d b) :
    ((shiftFrom p a).fvarLeaves.all fun l => (shiftFrom p b).fvarLeaves.contains l) = a.fvarLeaves.all fun l => b.fvarLeaves.contains l :=
  fvarLeaves_all_contains_shiftFrom h (ws.2 wa) (ws.2 wb)

theorem _root_.ConLeche.Rules.Red.scoped (wf : EnvWF env) {d e e'} (r : Red env d e e') (h : WS d e) : WS d e' :=
  ws.1 ((Derived.scopedIn wf).1 r (S := fun _ => True) ⟨ws.2 h, fun _ _ => trivial⟩).1
theorem _root_.ConLeche.Rules.Infer.scoped (wf : EnvWF env) {g d e t} (r : Infer env g d e t) (h : WS d e) : WS d t :=
  ws.1 ((Derived.scopedIn wf).2 r (S := fun _ => True) ⟨ws.2 h, fun _ _ => trivial⟩).1

theorem op {p d : Nat} (h : p ≤ d) (b ty : Expr) :
    shiftFrom p (b.instantiate1 (.fvar d ty)) = (shiftFrom p b).instantiate1 (.fvar (d + 1) (shiftFrom p ty)) :=
  shiftFrom_instantiate1 h b 0
theorem ig {p : Nat} (b v : Expr) :
    shiftFrom p (b.instantiate1 v) = (shiftFrom p b).instantiate1 (shiftFrom p v) := shiftFrom_instantiate1_gen b 0
theorem opened {d : Nat} {b ty : Expr} (h : WS d ty) (hb : WS d b) :
    WS (d + 1) (b.instantiate1 (.fvar d ty)) := WS.instantiate1 h 0 hb
theorem fresh {d : Nat} {ty : Expr} (h : WS d ty) : WS (d + 1) (.fvar d ty) := ⟨Nat.lt_succ_self d, h⟩
theorem up {d : Nat} {e : Expr} (h : WS d e) : WS (d + 1) e := h.mono (Nat.le_succ d)
theorem argD {d : Nat} {e : Expr} (h : WS d e) (i : Nat) : WS d (e.getAppArgs.getD i (.bvar 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : e.getAppArgs[i]? with
  | none => exact True.intro
  | some x => exact h.getAppArgs x (List.mem_of_getElem? hi)
theorem sapp (p : Nat) (f a : Expr) : shiftFrom p (.app f a) = .app (shiftFrom p f) (shiftFrom p a) := rfl
theorem sfv {p d : Nat} (h : p ≤ d) (ty : Expr) : shiftFrom p (.fvar d ty) = .fvar (d + 1) (shiftFrom p ty) := shiftFrom_fvar_ge h ty
theorem head {p : Nat} {e : Expr} {c us} (h : e.getAppFn = .const c us) : (shiftFrom p e).getAppFn = .const c us := by
  rw [getAppFn_shiftFrom, h]; rfl
theorem projs {d : Nat} {T : Name} {b : Expr} (h : WS d b) (n : Nat) : ∀ x ∈ etaProjs T b n, WS d x := by
  intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact h

mutual
theorem red (wf : EnvWF env) : ∀ {d : Nat} {e e' : Expr}, Red env d e e' → ∀ {p : Nat}, p ≤ d → WS d e →
    Red env (d + 1) (shiftFrom p e) (shiftFrom p e')
  | _, _, _, .refl, _, _, _ => .refl
  | _, _, _, .trans h₁ h₂, _, hp, w => .trans (red wf h₁ hp w) (red wf h₂ hp (h₁.scoped wf w))
  | _, _, _, .appFn h, _, hp, w => .appFn (red wf h hp w.1)
  | _, _, _, .projArg h, _, hp, w => .projArg (red wf h hp w)
  | _, _, _, .beta, _, _, _ => by rw [ig]; exact .beta
  | _, _, _, .zeta, _, _, _ => by rw [ig]; exact .zeta
  | _, _, _, .delta h, p, _, _ => .delta (by rw [unfoldDefinition_shiftFrom wf, h]; rfl)
  | _, _, _, .natLit h, _, _, _ => by rw [shiftFrom_natLitToConstructor]; exact .natLit h
  | _, _, _, .strProj h t, _, _, _ => .strProj h t
  | _, _, _, .strOfList h, _, _, _ => by rw [strLitOfList_shiftFrom]; exact .strOfList h
  | _, _, _, .byteProj h t, _, _, _ => by rw [byteLitData_shiftFrom]; exact .byteProj h t
  | _, _, _, .natSucc h r l, _, hp, w => .natSucc h (red wf r hp w.2) (by rw [rawNatLit?_shiftFrom]; exact l)
  | _, _, x, .natOp hc r₁ l₁ r₂ l₂ ho, p, hp, w => by
    have e : shiftFrom p x = x := by
      rcases Verify.natOpResult_cases ho with ⟨n, h⟩ | ⟨_, h | h⟩ <;> (rw [h]; rfl)
    rw [e]
    exact .natOp hc (red wf r₁ hp w.1.2) (by rw [rawNatLit?_shiftFrom]; exact l₁) (red wf r₂ hp w.2)
      (by rw [rawNatLit?_shiftFrom]; exact l₂) ho
  | _, _, _, .byteSize h r l, _, hp, w => .byteSize h (red wf r hp w.2) (by rw [rawByteLit?_shiftFrom]; exact l)
  | _, _, _, .byteGet h r₁ l₁ r₂ l₂, _, hp, w => .byteGet h (red wf r₁ hp w.1.2) (by rw [rawByteLit?_shiftFrom]; exact l₁)
      (red wf r₂ hp w.2) (by rw [rawNatLit?_shiftFrom]; exact l₂)
  | _, _, _, .proj h₁ h₂ h₃ h₄ h₅ h₆ h₇, p, _, _ => by
    rw [← getD_map_shiftFrom, ← getAppArgs_shiftFrom]
    exact .proj h₁ (head h₂) h₃ (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₄) h₅ h₆
      (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₇)
  | d, e, _, .iota (cv := cv) (mI := mI) (rP := rP) (isK := isK) (rules := rules) (us := us) (major := major) (usj := usj)
      (cvj := cvj) (cnP := cnP) (rl := rl) (c3 := c3) (residual := residual) h₁ hfc h₃ h₄ hr h₆ hfj hrule h₉ hcase hlv hpar hpeel hcert hres hidx, p, hp, w => by
    have wm : WS d major := hr.scoped wf (argD w mI)
    have hpins : ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.hasFvar = false := fun lvls pins hf' pin hpin =>
      (((wf.consts _ (Env.find?_mem hfc)).2.2.2.2.2 cv mI rP isK rules rfl rl (List.mem_of_find?_eq_some hrule)).2.2.2.2 lvls pins hf').2.2.1 pin hpin |>.1
    have htel : (cvj.type.instantiateLevelParams cvj.levelParams usj).hasFvar = false := by
      rw [hasFvar_instantiateLevelParams]; exact (wf.consts _ (Env.find?_mem hfj)).1
    have hrhs : ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams cv.levelParams us).hasFvar = false := by
      rw [hasFvar_instantiateLevelParams]
      exact Expr.hasFvar_lamBody _ ((wf.consts _ (Env.find?_mem hfc)).2.2.2.2.2 cv mI rP isK rules rfl rl (List.mem_of_find?_eq_some hrule)).1
    have hout : shiftFrom p (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) =
        rl.iotaReduct cv.levelParams us rP ((shiftFrom p e).getAppArgs.take rP ++ (shiftFrom p major).getAppArgs.drop cnP) := by
      rw [getAppArgs_shiftFrom, getAppArgs_shiftFrom, RecRule.iotaReduct_eq_instSpine, RecRule.iotaReduct_eq_instSpine,
        shiftFrom_instSpine, shiftFrom_eq_self_of_not_hasFvar hrhs, List.map_append, List.map_take, List.map_drop]
      simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
    have hfst := recFireComparands_fst_congr (cnP := cnP) rl cv.levelParams us cvj.levelParams (shiftFrom p e).getAppArgs e.getAppArgs rP
    have hsnd := recFireComparands_snd_shift (cnP := cnP) (p := p) rl cv.levelParams us cvj.levelParams e.getAppArgs rP hpins
    have hlen : (shiftFrom p e).getAppArgs.length = e.getAppArgs.length := by rw [getAppArgs_shiftFrom, List.length_map]
    rw [hout]
    refine .iota (c3 := c3) (residual := shiftFrom p residual) (head h₁) hfc (hlen.trans h₃) h₄ ?_ (head h₆) hfj hrule
      (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₉) (by rw [hfst]; exact hcase) (fun h => by rw [hfst]; exact hlv h) (fun h => ?_)
      (by rw [hlen]; exact hpeel) (fun h => ?_) (fun h n => ?_) (fun h n => ?_)
    · rw [getAppArgs_shiftFrom, getD_map_shiftFrom]; exact red wf hr hp (argD w mI)
    · rw [getAppArgs_shiftFrom, getAppArgs_shiftFrom, hsnd, ← List.map_take]
      exact list wf (hpar h) hp (fun x hx => wm.getAppArgs x (List.mem_of_mem_take hx))
        (comparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP (fun x hx => w.getAppArgs x hx) hpins)
    · have := certs wf (hcert h) hp (WS.of_not_hasFvar htel) (fun x hx => wm.getAppArgs x hx)
      rwa [shiftFrom_eq_self_of_not_hasFvar htel, ← getAppArgs_shiftFrom] at this
    · have := ConLeche.piResidual_shiftFrom (p := p) major.getAppArgs (cvj.type.instantiateLevelParams cvj.levelParams usj)
      rw [shiftFrom_eq_self_of_not_hasFvar htel, hres h n] at this
      rw [getAppArgs_shiftFrom]; exact this
    · rw [getAppArgs_shiftFrom, getAppArgs_shiftFrom, ← List.map_drop, ← List.map_take, ← List.map_drop]
      exact list wf (hidx h n) hp
        (fun x hx => (Depth.residual (hres h n) (WS.of_not_hasFvar htel) (fun x hx => wm.getAppArgs x hx)).getAppArgs x (List.mem_of_mem_drop hx))
        (fun x hx => w.getAppArgs x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
  | d, _, _, .rescueK (tmaj := tmaj) (cnP := cnP) (ust := ust) (rl := rl) h₁ h₂ h₃ h₄ i₁ r₁ h₅ h₆ h₇ hfab hws hbd hlv i₂ e₂ i₃ i₄ r₂ hz, p, hp, w => by
    have wt := i₁.scoped wf w
    have wj := r₁.scoped wf wt
    have wfab := WS.of_wscopedB hws
    refine .rescueK h₁ h₂ h₃ h₄ (infer wf i₁ hp w) (red wf r₁ hp wt) (head h₅) h₆ (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₇) ?_
      (by rw [wscopedB_shiftFrom _ hp]; exact hws) (by rw [looseBVarsBounded_shiftFrom]; exact hbd)
      (by rw [contained hp wfab w]; exact hlv) (infer wf i₂ hp wfab)
      (eq wf e₂ hp wj (i₂.scoped wf wfab)) (infer wf i₃ hp w) (infer wf i₄ hp (i₃.scoped wf w)) (red wf r₂ hp (i₄.scoped wf (i₃.scoped wf w))) hz
    rw [hfab, shiftFrom_mkAppN, getAppArgs_shiftFrom, List.map_take]; rfl
  | d, _, _, .rescueEta h₁ h₂ h₃ h₄ i₁ r₁ h₅ h₆ h₇ hfab hws hbd hlv, p, hp, w => by
    have wt := i₁.scoped wf w
    refine .rescueEta h₁ h₂ h₃ h₄ (infer wf i₁ hp w) (red wf r₁ hp wt) (head h₅) (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₆) h₇ ?_
      (by rw [wscopedB_shiftFrom _ hp]; exact hws) (by rw [looseBVarsBounded_shiftFrom]; exact hbd)
      (by rw [contained hp (WS.of_wscopedB hws) w]; exact hlv)
    rw [hfab, shiftFrom_mkAppN, getAppArgs_shiftFrom, etaFabArgsE_shift]; rfl

theorem eq (wf : EnvWF env) : ∀ {d : Nat} {a b : Expr}, DefEq env d a b → ∀ {p : Nat}, p ≤ d → WS d a → WS d b →
    DefEq env (d + 1) (shiftFrom p a) (shiftFrom p b)
  | _, _, _, .refl, _, _, _, _ => .refl
  | _, _, _, .symm h, _, hp, wa, wb => .symm (eq wf h hp wb wa)
  | _, _, _, .redL r h, _, hp, wa, wb => .redL (red wf r hp wa) (eq wf h hp (r.scoped wf wa) wb)
  | _, _, _, .sort h, _, _, _, _ => .sort h
  | _, _, _, .fvar, _, _, _, _ => by rw [shiftFrom_fvar, shiftFrom_fvar]; exact .fvar
  | _, _, _, .const h, _, _, _, _ => .const h
  | _, _, _, .natZero, _, _, _, _ => .natZero
  | _, _, _, .natSucc h, _, hp, wa, wb => .natSucc (eq wf h hp trivial wb.2)
  | _, _, _, .forallE h₁ h₂, _, hp, wa, wb => .forallE (eq wf h₁ hp wa.1 wb.1) (by
      rw [← op hp, ← op hp]; exact eq wf h₂ (Nat.le_succ_of_le hp) (opened wb.1 wa.2) (opened wb.1 wb.2))
  | _, _, _, .lams h, _, hp, wa, wb => .lams (lams wf h hp wa wb)
  | _, _, _, .app h₁ h₂, _, hp, wa, wb => .app (eq wf h₁ hp wa.1 wb.1) (eq wf h₂ hp wa.2 wb.2)
  | _, _, _, .proj h, _, hp, wa, wb => .proj (eq wf h hp wa wb)
  | _, _, _, .eta (t₁ := t) hn i r h₁ h₂ i₂ h₃, p, hp, wa, wb => by
    have wP := r.scoped wf (i.scoped wf wb)
    have wo := opened wa.1 wa.2
    have hp' := Nat.le_succ_of_le hp
    refine .eta (by rw [ioNeutral_shiftFrom]; exact hn) (infer wf i hp wb) (red wf r hp (i.scoped wf wb)) (eq wf h₁ hp wP.1 wa.1) ?_ ?_ ?_ (t₁ := shiftFrom p t)
    · rw [← op hp, ← sfv hp]; exact eq wf h₂ hp' wo ⟨up wb, fresh wa.1⟩
    · rw [← op hp]; exact infer wf i₂ hp' wo
    · rw [← op hp]; exact eq wf h₃ hp' (i₂.scoped wf wo) (opened wa.1 wP.2)
  | _, _, _, .proofFast h₁ h₂, _, _, _, _ => .proofFast (by rw [isProofFast_shiftFrom]; exact h₁) (by rw [isProofFast_shiftFrom]; exact h₂)
  | _, _, _, .proofIrrel i₁ i₂ r₁ z₁ i₃ i₄ r₂ z₂, _, hp, wa, wb =>
    .proofIrrel (infer wf i₁ hp wa) (infer wf i₂ hp (i₁.scoped wf wa)) (red wf r₁ hp (i₂.scoped wf (i₁.scoped wf wa))) z₁
      (infer wf i₃ hp wb) (infer wf i₄ hp (i₃.scoped wf wb)) (red wf r₂ hp (i₄.scoped wf (i₃.scoped wf wb))) z₂
  | _, _, _, .structEta i r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ l₁ l₂, _, hp, wa, wb => by
    have wt := i.scoped wf wb
    have wT := r.scoped wf wt
    refine .structEta (infer wf i hp wb) (red wf r hp wt) (head h₁) h₂ (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₃) (head h₄) h₅ h₆ h₇ h₈
      (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₉) h₁₀ h₁₁ h₁₂ ?_ ?_
    · rw [getAppArgs_shiftFrom, getAppArgs_shiftFrom, ← List.map_take]
      exact list wf l₁ hp (fun x hx => wa.getAppArgs x (List.mem_of_mem_take hx)) (fun x hx => wT.getAppArgs x hx)
    · rw [getAppArgs_shiftFrom, etaProjs_shift, ← List.map_drop]
      exact list wf l₂ hp (fun x hx => wa.getAppArgs x (List.mem_of_mem_drop hx)) (projs wb _)
  | _, _, _, .unitLike i₁ r₁ n₁ u i₂ r₂ n₂ h, _, hp, wa, wb =>
    .unitLike (infer wf i₁ hp wa) (red wf r₁ hp (i₁.scoped wf wa)) (by rw [isForallE_shiftFrom, ioNeutral_shiftFrom]; exact n₁)
      (unit wf u hp (r₁.scoped wf (i₁.scoped wf wa))) (infer wf i₂ hp wb) (red wf r₂ hp (i₂.scoped wf wb))
      (by rw [isForallE_shiftFrom, ioNeutral_shiftFrom]; exact n₂)
      (eq wf h hp (r₁.scoped wf (i₁.scoped wf wa)) (r₂.scoped wf (i₂.scoped wf wb)))
  | _, _, _, .etaExpand n₁ n₂ i₁ i₂ h e, _, hp, wa, wb =>
    .etaExpand (by rw [ioNeutral_shiftFrom]; exact n₁) (by rw [ioNeutral_shiftFrom]; exact n₂) (infer wf i₁ hp wa) (infer wf i₂ hp wb)
      (eq wf h hp (i₂.scoped wf wb) (i₁.scoped wf wa)) (expand wf e hp wa wb (i₁.scoped wf wa))
  | _, _, _, .recEta n i t h, _, hp, wa, wb =>
    have q := tele wf t hp wb (i.scoped wf wb)
    .recEta (by rw [ioNeutral_shiftFrom]; exact n) (infer wf i hp wb) q.1 (eq wf h hp wa q.2)

theorem tele (wf : EnvWF env) : ∀ {d : Nat} {f T e : Expr}, RecEtaTele env d f T e → ∀ {p : Nat}, p ≤ d → WS d f → WS d T →
    RecEtaTele env (d + 1) (shiftFrom p f) (shiftFrom p T) (shiftFrom p e) ∧ WS d e
  | _, _, _, _, .done r i h, _, hp, w, wT =>
    ⟨.done (red wf r hp w) (infer wf i hp (r.scoped wf w)) (eq wf h hp (i.scoped wf (r.scoped wf w)) wT), r.scoped wf w⟩
  | d, _, _, _, .step (e := e) r t, p, hp, w, wT => by
    have wP := r.scoped wf wT
    have q := tele wf t (Nat.le_succ_of_le hp) ⟨up w, fresh wP.1⟩ (opened wP.1 wP.2)
    refine ⟨?_, wP.1, WS.abstract1 0 q.2⟩
    have := RecEtaTele.step (red wf r hp wT) (by rw [← op hp, ← sfv hp]; exact q.1)
    rwa [← shiftFrom_abstract1 hp e 0] at this

theorem expand (wf : EnvWF env) : ∀ {d : Nat} {a b T : Expr}, DefEqExpand env d a b T → ∀ {p : Nat}, p ≤ d → WS d a → WS d b → WS d T →
    DefEqExpand env (d + 1) (shiftFrom p a) (shiftFrom p b) (shiftFrom p T)
  | _, _, _, _, .done h, _, hp, wa, wb, _ => .done (eq wf h hp wa wb)
  | _, _, _, _, .step h, _, hp, wa, wb, wT => .step (by
      rw [← op hp, ← sfv hp]
      exact expand wf h (Nat.le_succ_of_le hp) ⟨up wa, fresh wT.1⟩ ⟨up wb, fresh wT.1⟩ (opened wT.1 wT.2))

theorem unit (wf : EnvWF env) : ∀ {d : Nat} {T : Expr}, UnitLike env d T → ∀ {p : Nat}, p ≤ d → WS d T →
    UnitLike env (d + 1) (shiftFrom p T)
  | _, _, .pi r h, _, hp, w =>
    have wP := r.scoped wf w
    .pi (red wf r hp w) (by rw [← op hp]; exact unit wf h (Nat.le_succ_of_le hp) (opened wP.1 wP.2))
  | _, _, .struct r hs h, p, hp, w =>
    .struct (red wf r hp w) (by rw [unitLikeShape_shiftFrom wf, hs]; rfl) (fields wf h hp (shape wf (r.scoped wf w) hs))

theorem fields (wf : EnvWF env) : ∀ {d n : Nat} {T : Expr}, UnitFields env d T n → ∀ {p : Nat}, p ≤ d → WS d T →
    UnitFields env (d + 1) (shiftFrom p T) n
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .prop i r z h, _, hp, w => .prop (infer wf i hp w.1) (red wf r hp (i.scoped wf w.1)) z
      (by rw [← op hp]; exact fields wf h (Nat.le_succ_of_le hp) (opened w.1 w.2))
  | _, _, _, .unit u h, _, hp, w => .unit (unit wf u hp w.1) (by rw [← op hp]; exact fields wf h (Nat.le_succ_of_le hp) (opened w.1 w.2))

theorem lams (wf : EnvWF env) : ∀ {d : Nat} {a b : Expr}, DefEqLams env d a b → ∀ {p : Nat}, p ≤ d → WS d a → WS d b →
    DefEqLams env (d + 1) (shiftFrom p a) (shiftFrom p b)
  | _, _, _, .refl, _, _, _, _ => .refl
  | _, _, _, .inner (t₁ := t) (t₂ := t') h₁ h₂ i₁ i₂ h₃, p, hp, wa, wb => by
    have hp' := Nat.le_succ_of_le hp
    have o₁ := opened wb.1 wa.2
    have o₂ := opened wb.1 wb.2
    refine .inner (eq wf h₁ hp wa.1 wb.1) ?_ (t₁ := shiftFrom p t) (t₂ := shiftFrom p t') ?_ ?_ (eq wf h₃ hp' (i₁.scoped wf o₁) (i₂.scoped wf o₂))
    · rw [← op hp, ← op hp]; exact eq wf h₂ hp' o₁ o₂
    · rw [← op hp]; exact infer wf i₁ hp' o₁
    · rw [← op hp]; exact infer wf i₂ hp' o₂
  | _, _, _, .outer h₁ h₂, _, hp, wa, wb => .outer (eq wf h₁ hp wa.1 wb.1) (by
      rw [← op hp, ← op hp]; exact lams wf h₂ (Nat.le_succ_of_le hp) (opened wb.1 wa.2) (opened wb.1 wb.2))

theorem infer (wf : EnvWF env) : ∀ {g : Grade} {d : Nat} {e t : Expr}, Infer env g d e t → ∀ {p : Nat}, p ≤ d → WS d e →
    Infer env g (d + 1) (shiftFrom p e) (shiftFrom p t)
  | _, _, _, _, .sort, _, _, _ => .sort
  | _, _, _, _, .fvar (idx := i) (ty := ty) h, p, _, w => by
    simp only [shiftFrom]
    split
    · exact .fvar (Nat.succ_lt_succ h)
    · rename_i hi
      rw [shiftFrom_eq_self (w.2.mono (Nat.le_of_lt (Nat.lt_of_not_le hi))).fvarsBelow]
      exact .fvar (Nat.lt_succ_of_lt h)
  | _, _, _, _, .const (us := us) (ci := ci) hf hl, _, _, _ => by
    have h : (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us).hasFvar = false :=
      (hasFvar_instantiateLevelParams ..).trans (wf.consts _ (Env.find?_mem hf)).1
    rw [shiftFrom_eq_self_of_not_hasFvar h]
    exact .const hf hl
  | _, _, _, _, .natLit h, _, _, _ => .natLit h
  | _, _, _, _, .strLit h t, _, _, _ => .strLit h t
  | _, _, _, _, .byteLit h t, _, _, _ => .byteLit h t
  | _, _, _, _, .forallE i₁ r₁ i₂ r₂, _, hp, w =>
    have o := opened w.1 w.2
    .forallE (infer wf i₁ hp w.1) (red wf r₁ hp (i₁.scoped wf w.1)) (by rw [← op hp]; exact infer wf i₂ (Nat.le_succ_of_le hp) o)
      (red wf r₂ (Nat.le_succ_of_le hp) (i₂.scoped wf o))
  | _, _, _, _, .lam (bt := bt) i₁ r₁ i₂, p, hp, w => by
    have q := Infer.lam (fun h => infer wf (i₁ h) hp w.1) (fun h => red wf (r₁ h) hp ((i₁ h).scoped wf w.1))
      (by rw [← op hp]; exact infer wf i₂ (Nat.le_succ_of_le hp) (opened w.1 w.2))
    rwa [← shiftFrom_abstract1 hp bt 0] at q
  | _, _, _, _, .letE i₁ r₁ i₂ h i₃, _, hp, w =>
    .letE (fun g => infer wf (i₁ g) hp w.1) (fun g => red wf (r₁ g) hp ((i₁ g).scoped wf w.1)) (fun g => infer wf (i₂ g) hp w.2.1)
      (fun g => eq wf (h g) hp ((i₂ g).scoped wf w.2.1) w.1)
      (by rw [← ig]; exact infer wf i₃ hp (WS.instantiate1_gen w.2.1 0 w.2.2))
  | _, _, _, _, .app i₁ r₁ i₂ h, _, hp, w => by
    have wP := r₁.scoped wf (i₁.scoped wf w.1)
    rw [ig]
    exact .app (infer wf i₁ hp w.1) (red wf r₁ hp (i₁.scoped wf w.1)) (fun g => infer wf (i₂ g) hp w.2)
      (fun g => eq wf (h g) hp ((i₂ g).scoped wf w.2) wP.1)
  | _, _, _, _, .proj (us := us) i r h₁ h₂ h₃ h₄ h₅, _, hp, w => by
    rw [ProjEntry.typeAt_shiftFrom wf h₂ us h₃, ← getAppArgs_shiftFrom]
    exact .proj (infer wf i hp w) (red wf r hp (i.scoped wf w)) (head h₁) h₂ (by rw [getAppArgs_shiftFrom, List.length_map]; exact h₃) h₄ h₅

theorem certs (wf : EnvWF env) : ∀ {d : Nat} {T : Expr} {as : List Expr}, CertsF env d T as → ∀ {p : Nat}, p ≤ d → WS d T →
    (∀ x ∈ as, WS d x) → CertsF env (d + 1) (shiftFrom p T) (as.map (shiftFrom p))
  | _, _, _, .nil, _, _, _, _ => .nil
  | _, _, _, .cert i h c, _, hp, w, ws =>
    have wa := ws _ List.mem_cons_self
    .cert (infer wf i hp wa) (eq wf h hp (i.scoped wf wa) w.1)
      (by rw [← ig]; exact certs wf c hp (WS.instantiate1_gen wa 0 w.2) fun x hx => ws x (List.mem_cons_of_mem _ hx))

theorem list (wf : EnvWF env) : ∀ {d : Nat} {as bs : List Expr}, DefEqList env d as bs → ∀ {p : Nat}, p ≤ d →
    (∀ x ∈ as, WS d x) → (∀ x ∈ bs, WS d x) → DefEqList env (d + 1) (as.map (shiftFrom p)) (bs.map (shiftFrom p))
  | _, _, _, .nil, _, _, _, _ => .nil
  | _, _, _, .cons h t, _, hp, wa, wb => .cons (eq wf h hp (wa _ List.mem_cons_self) (wb _ List.mem_cons_self))
      (list wf t hp (fun x hx => wa x (List.mem_cons_of_mem _ hx)) (fun x hx => wb x (List.mem_cons_of_mem _ hx)))
end

/-- A fact found at depth `d` holds at every deeper one. -/
theorem red_deeper (wf : EnvWF env) {d d' : Nat} (h : d ≤ d') {e e' : Expr} (r : Red env d e e') (w : WS d e) : Red env d' e e' := by
  induction h with
  | refl => exact r
  | step h ih =>
    have := red wf ih (Nat.le_refl _) (w.mono h)
    rwa [shiftFrom_eq_self (w.mono h).fvarsBelow, shiftFrom_eq_self ((r.scoped wf w).mono h).fvarsBelow] at this
theorem eq_deeper (wf : EnvWF env) {d d' : Nat} (h : d ≤ d') {a b : Expr} (r : DefEq env d a b) (wa : WS d a) (wb : WS d b) :
    DefEq env d' a b := by
  induction h with
  | refl => exact r
  | step h ih =>
    have := eq wf ih (Nat.le_refl _) (wa.mono h) (wb.mono h)
    rwa [shiftFrom_eq_self (wa.mono h).fvarsBelow, shiftFrom_eq_self (wb.mono h).fvarsBelow] at this
theorem infer_deeper (wf : EnvWF env) {d d' : Nat} (h : d ≤ d') {g : Grade} {e t : Expr} (r : Infer env g d e t) (w : WS d e) :
    Infer env g d' e t := by
  induction h with
  | refl => exact r
  | step h ih =>
    have := infer wf ih (Nat.le_refl _) (w.mono h)
    rwa [shiftFrom_eq_self (w.mono h).fvarsBelow, shiftFrom_eq_self ((r.scoped wf w).mono h).fvarsBelow] at this
end Depth
