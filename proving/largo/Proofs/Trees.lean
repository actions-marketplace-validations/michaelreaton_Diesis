-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Translation
import ConLeche.Verify.CheckerF
import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.CheckDecls
import ConLeche.Kernel.Inductives.BlockTail
import ConLeche.Verify.Cached.GenRecC
set_option maxHeartbeats 2000000
encode ConLeche.Name ConLeche.Level ConLeche.Literal ConLeche.Expr ConLeche.ReducibilityHint ConLeche.ConstantVal ConLeche.RecRuleFire ConLeche.RecRule ConLeche.IndFlags ConLeche.IndCaps ConLeche.ConstantInfo ConLeche.ProjTable ConLeche.Env
encode ConLeche.PropWhen
/-- Which kind of error it is. The message is left out. -/
instance : Machine.Enc ConLeche.CheckError := ⟨fun | .notImplemented _ => .con 0 [] | .invalid _ => .con 1 [] | .internal _ => .con 2 []⟩
encode ConLeche.MemberShape
encode ConLeche.RecShape
encode ConLeche.BlockShape ConLeche.ProjEntry
encode ConLeche.NestKey ConLeche.NestHole ConLeche.NestFieldKind ConLeche.NestCtorNf ConLeche.NestState
encode ConLeche.TargetMajor
encode ConLeche.ClassKey ConLeche.ClassSlot ConLeche.ClassRead ConLeche.RecFieldKind ConLeche.ClassField ConLeche.ClassCtor
encode ConLeche.ClassGen
encode ConLeche.IotaParts ConLeche.IotaEqn ConLeche.DeltaStep ConLeche.LazyRes ConLeche.CheckMode ConLeche.NatOpPinSet ConLeche.BasisKind ConLeche.QuotKind ConLeche.Declaration
instance [Machine.Enc E] : Machine.Enc (ConLeche.BlockPass E) :=
  ⟨fun p => .con 0 [Machine.enc p.env₁, Machine.enc p.p, Machine.enc p.kinds, Machine.enc p.params, Machine.enc p.rd, Machine.enc p.cls, Machine.enc p.tbl]⟩

namespace Machine
open ConLeche
theorem key_name (c : ConstantInfo) : (enc c).key = enc c.name := by cases c <;> rfl
theorem find_in {k : Name} : ∀ {l : List ConstantInfo} {w : Val}, FindIn (enc k) (enc l) w → w = enc (l.find? (·.name == k))
  | [], w, h => by
    generalize hk : enc k = x at h; generalize hl : enc ([] : List ConstantInfo) = y at h
    cases h <;> first | rfl | cases hl
  | c :: cs, w, h => by
    generalize hk : enc k = x at h; generalize hl : enc (c :: cs) = y at h
    cases h with
    | none => cases hl
    | here _ _ e =>
      cases hl; subst hk; rw [show Val.key (enc c) = _ from key_name c] at e
      cases enc_inj.mp e
      simp [List.find?]; rfl
    | next _ _ _ e h =>
      cases hl; subst hk
      have e : c.name ≠ k := fun f => e (by rw [← f]; exact key_name c)
      rw [find_in h]; simp only [List.find?]; rw [beq_false_of_ne e]
theorem Den.findEnv {T O n ρ x y} {env : Env} {k : Name} (hx : Den T O n ρ x (enc env.consts)) (hy : Den T O n ρ y (enc k)) :
    Den T O n ρ (.prim .find [x, y]) (enc (env.find? k)) :=
  prim2 hx hy fun w h => by
    generalize hl : enc env.consts = l at h; generalize hk : enc k = k' at h
    cases h; subst hl; subst hk; exact find_in ‹_›
/-- The context of the walk without the function in it. -/
def nestContextParts (p : BlockShape) (find? : Name → Option ConstantInfo) : CheckM (List ConLeche.Expr × List ConLeche.Expr) := do
  let cvTa0 ← unwrapOr p.formers.head? (.internal "direct rec: no type former")
  let pq ← unwrapOr (openPisAtFvars p.nP cvTa0.type 0) (.internal "direct rec: type former telescope")
  let holes ← unwrapOr (nestHoles (p.nestCtx pq.1 find?)) (.internal "direct rec: a member is not a stored former")
  pure (pq.1, holes)
theorem nestContext_eq (p : BlockShape) (find? : Name → Option ConstantInfo) (k : NestCtx × List ConLeche.Expr → CheckM α) :
    (blockNestCtx p find? >>= k) = (nestContextParts p find? >>= fun q => k (p.nestCtx q.1 find?, q.2)) := by
  simp only [blockNestCtx, nestContextParts, bind_assoc, pure_bind]
end Machine
