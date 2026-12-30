-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

module
public import ConLeche.Model.IndTier
public import ConLeche.Rules.Rel
@[expose] public section
/-!
# What the rules never break

A derivation only rearranges the terms it is about, with the operations con-leche lists in `ReduceOps` and `InferOps`
(`Verify/KnotPres.lean`, there for the runs of its core).  So a property that these operations keep is kept by every derivation.
-/
open ConLeche ConLeche.Rules ConLeche.Expr
namespace Derived
variable {env : Env} {ι : Type} {P : ι → Nat → Expr → Prop}

/-- What the two rescues of a stuck major ask of a property: the fabricated term is checked for its scope. -/
def RescueOk (P : ι → Nat → Expr → Prop) : Prop := ∀ {i d major fab}, P i d major →
  fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
  fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true → P i d fab

theorem getD_of {Q : Expr → Prop} {l : List Expr} {i : Nat} (h : i < l.length) (hl : ∀ x ∈ l, Q x) (x : Expr) :
    Q (l.getD i x) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact hl _ (List.getElem_mem h)

theorem red_keeps (ops : ReduceOps env P) (res : RescueOk P)
    (str : ∀ i d s, P i d (strLitOfList s))
    (proj : ∀ {i d sn k e e'}, P i d (.proj sn k e) → P i d e' → P i d (.proj sn k e')) :
    ∀ {d : Nat} {e e' : Expr}, Red env d e e' → ∀ {i}, P i d e → P i d e'
  | _, _, _, .refl, _, h => h
  | _, _, _, .trans h₁ h₂, _, h => red_keeps ops res str proj h₂ (red_keeps ops res str proj h₁ h)
  | _, _, _, .appFn h₁, _, h => ops.appCongr h (red_keeps ops res str proj h₁ (ops.appFn h))
  | _, _, _, .projArg h₁, _, h => proj h (red_keeps ops res str proj h₁ (ops.projSub h))
  | _, _, _, .beta, _, h => ops.beta h
  | _, _, _, .zeta, _, h => ops.zeta h
  | _, _, _, .delta hu, _, h => ops.delta hu h
  | _, _, _, .natLit (n := n) hs, _, h => by
    have := ops.litCtor h
    simpa [litToCtorIfNat, hs] using this
  | _, _, _, .strProj hs _, _, _ => ops.byteLit _ (strLitStored_iff.mp hs).1
  | _, _, _, .strOfList _, _, _ => str _ _ _
  | _, _, _, .byteProj hs _, _, _ => ops.byteData _ hs
  | _, _, _, .proj _ _ hi hlen _ _ _, _, h => getD_of (by omega) (ops.args (ops.projSub h)) _
  | _, _, _, .natSucc _ _ _, _, _ => ops.natLit _
  | _, _, _, .natOp _ _ _ _ _ hr, _, _ => by
    rcases Verify.natOpResult_cases hr with ⟨n, rfl⟩ | ⟨_, rfl | rfl⟩
    · exact ops.natLit n
    · exact ops.boolLit _ (.inl rfl)
    · exact ops.boolLit _ (.inr rfl)
  | _, _, _, .byteSize _ _ _, _, _ => ops.natLit _
  | _, _, _, .byteGet _ _ _ _ _, _, _ => ops.natLit _
  | _, _, _, .iota hhead hrec hlen _ hmajor _ _ hrule hmlen _ _ _ _ _ _ _, i, h => by
    have hm := red_keeps ops res str proj hmajor (i := i) (getD_of (by omega) (ops.args h) _)
    refine ops.iota h hhead hrec (List.mem_of_find?_eq_some hrule) hlen hmlen fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact ops.args h x (List.mem_of_mem_take hx)
    · exact ops.args hm x (List.mem_of_mem_drop hx)
  | _, _, _, .rescueK _ _ _ _ _ _ _ _ _ _ hws hb hl _ _ _ _ _ _, _, h => res h hws hb hl
  | _, _, _, .rescueEta _ _ _ _ _ _ _ _ _ _ hws hb hl, _, h => res h hws hb hl

theorem infer_keeps (ops : ReduceOps env P) (iops : InferOps env P) (res : RescueOk P)
    (str : ∀ i d s, P i d (strLitOfList s))
    (proj : ∀ {i d sn k e e'}, P i d (.proj sn k e) → P i d e' → P i d (.proj sn k e')) :
    ∀ {g : Grade} {d : Nat} {e t : Expr}, Infer env g d e t → ∀ {i}, P i d e → P i d t
  | _, _, _, _, .sort, _, _ => iops.sort _
  | _, _, _, _, .fvar hlt, _, h => iops.fvar h hlt
  | _, _, _, _, .const hf _, _, h => iops.const h hf
  | _, _, _, _, .natLit hs, _, _ => iops.natType hs
  | _, _, _, _, .strLit hs _, _, _ => iops.strType hs
  | _, _, _, _, .byteLit hs _, _, _ => iops.byteType hs
  | _, _, _, _, .forallE _ _ _ _, _, _ => iops.sort _
  | _, _, _, _, .lam _ _ hb, _, h => iops.lam h fun _ hx => infer_keeps ops iops res str proj hb hx
  | _, _, _, _, .letE _ _ _ _ hb, _, h => infer_keeps ops iops res str proj hb (ops.zeta h)
  | _, _, _, _, .app hf hw _ _, _, h =>
    iops.piInst h (red_keeps ops res str proj hw (infer_keeps ops iops res str proj hf (ops.appFn h)))
  | _, _, _, _, .proj hp hw _ hent hlen _ _, _, h =>
    iops.projType h hent hlen (ops.args (red_keeps ops res str proj hw (infer_keeps ops iops res str proj hp (ops.projSub h))))

theorem scopedIn {env : Env} (wf : EnvWF env) :
    (∀ {d e e'}, Red env d e e' → ∀ {S}, ScopedIn S d e → ScopedIn S d e') ∧
    (∀ {g d e t}, Infer env g d e t → ∀ {S}, ScopedIn S d e → ScopedIn S d t) := by
  have ops := (wscoped_reduceOps (ι := Nat × Expr → Prop) wf).and (leaves_reduceOps wf id)
  have res : RescueOk (ι := Nat × Expr → Prop) (fun S d e => WScoped d e ∧ ∀ l ∈ e.fvarLeaves, S l) :=
    fun h hw _ hl => ⟨WScoped.of_wscopedB hw, fun l h' => h.2 l (by simpa using List.all_eq_true.mp hl l h')⟩
  have str : ∀ (S : Nat × Expr → Prop) d s, WScoped d (strLitOfList s) ∧ ∀ l ∈ (strLitOfList s).fvarLeaves, S l :=
    fun S d s => ⟨strLitOfList_WScoped d s, fun l h => by rw [strLitOfList_fvarLeaves] at h; cases h⟩
  have proj : ∀ {S : Nat × Expr → Prop} {d sn k e e'}, (WScoped d (.proj sn k e) ∧ ∀ l ∈ (Expr.proj sn k e).fvarLeaves, S l) →
      (WScoped d e' ∧ ∀ l ∈ e'.fvarLeaves, S l) →
      (WScoped d (.proj sn k e') ∧ ∀ l ∈ (Expr.proj sn k e').fvarLeaves, S l) :=
    fun _ h => ⟨by simpa [WScoped] using h.1, by simpa [fvarLeaves] using h.2⟩
  exact ⟨fun r _ h => red_keeps ops res str proj r h,
    fun r _ h => infer_keeps ops (scopedIn_inferOps wf) res str proj r h⟩

theorem leaves {env : Env} (wf : EnvWF env) {d : Nat} {e e' : Expr} (r : Red env d e e') :
    ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves :=
  red_keeps (i := (· ∈ e.fvarLeaves)) (leaves_reduceOps wf id)
    (fun h _ _ hl l h' => h l (by simpa using List.all_eq_true.mp hl l h'))
    (fun _ _ s l h => by rw [strLitOfList_fvarLeaves] at h; cases h)
    (fun _ h => by simpa [fvarLeaves] using h) r fun _ hl => hl

theorem closed {env : Env} (wf : EnvWF env) {d : Nat} {e e' : Expr} (r : Red env d e e')
    (h : e.looseBVarsBounded 0 = true) : e'.looseBVarsBounded 0 = true :=
  red_keeps (P := fun (_ : Unit) _ e => e.looseBVarsBounded 0 = true) (i := ()) (looseBVars_reduceOps wf)
    (fun _ _ hb _ => hb) (fun _ _ s => strLitOfList_looseBVars s 0)
    (fun _ h => by simpa [looseBVarsBounded] using h) r h

theorem closedType {env : Env} (wf : EnvWF env) {g : Grade} {d : Nat} {e t : Expr} (r : Infer env g d e t)
    (h : BVarClosed () d e) : BVarClosed () d t :=
  infer_keeps (P := BVarClosed) (i := ())
    ((looseBVars_reduceOps wf).and (leaves_reduceOps wf fun _ l => l.2.looseBVarsBounded 0 = true))
    (bvarClosed_inferOps wf)
    (fun h _ hb hl => ⟨hb, fun l h' => h.2 l (by simpa using List.all_eq_true.mp hl l h')⟩)
    (fun _ _ s => ⟨strLitOfList_looseBVars s 0, fun l h => by rw [strLitOfList_fvarLeaves] at h; cases h⟩)
    (fun _ h => ⟨by simpa [looseBVarsBounded] using h.1, by simpa [LeavesBounded, fvarLeaves] using h.2⟩) r h
end Derived
