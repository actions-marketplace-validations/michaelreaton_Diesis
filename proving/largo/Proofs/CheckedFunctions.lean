-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Cutoffs
import ConLeche.Model.IndTier
/-!
# The program

What the machine runs: a declaration is read from a tree, compared with it, and checked by con-leche's own `checkDecl`.
-/
decode ConLeche.Name ConLeche.Level ConLeche.Literal ConLeche.Expr ConLeche.ReducibilityHint ConLeche.ConstantVal ConLeche.RecRuleFire ConLeche.RecRule ConLeche.IndFlags ConLeche.IndCaps ConLeche.ConstantInfo ConLeche.QuotKind ConLeche.NatOpPinSet ConLeche.Declaration
namespace Machine
open ConLeche
/-- Trees are compared as a whole. -/
noncomputable instance : DecidableEq Val := fun _ _ => Classical.propDecidable _
abbrev limit : Nat := maxNatSizeDefault
/-- The pinned values that some checks compare with. -/
noncomputable def readPins (tree : Val) : CheckM (List NatOpPinSet) :=
  match (dec tree : Option (List NatOpPinSet)) with
  | none => .error (.invalid "these are no pins")
  | some pins => if enc pins = tree then .ok pins else .error (.invalid "these are no pins")
theorem readPins_ok {pins : List NatOpPinSet} {tree : Val} (h : readPins tree = .ok pins) : enc pins = tree := by
  unfold readPins at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h
/-- One declaration after others. -/
noncomputable def check (pins : List NatOpPinSet) (env : Env) (tree : Val) : CheckM Env :=
  match (dec tree : Option Declaration) with
  | none => .error (.invalid "this is no declaration")
  | some d => if enc d = tree then checkDecl (.verified limit) (pureOps (.verified limit)) false pins env d else .error (.invalid "this is no declaration")

theorem check_ok {pins : List NatOpPinSet} {env env' : Env} {tree : Val} (h : check pins env tree = .ok env') :
    ∃ d, enc d = tree ∧ checkDecl (.verified limit) (pureOps (.verified limit)) false pins env d = .ok env' := by
  unfold check at h
  split at h
  · cases h
  · split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h

/-! ### Whether a declaration is stored -/

/-- The environment has a constant with this name, these universe parameters and this type. -/
def storesConstant (env : Env) (val : ConstantVal) : Bool :=
  match env.find? val.name with
  | some c => decide (c.toConstantVal = val)
  | none => false
/-- It has all of these. -/
def storesConstants (env : Env) : List ConstantInfo → Bool
  | [] => true
  | c :: cs => storesConstant env c.toConstantVal && storesConstants env cs
/-- It has a definition with this name, these universe parameters, this type and this value. -/
def storesDefinition (env : Env) (val : ConstantVal) (value : ConLeche.Expr) : Bool :=
  match env.find? val.name with
  | some (.defnInfo val' value' _) => decide (val' = val) && decide (value' = value)
  | _ => false
/-- What a declaration says is stored. `sorryAx` never is, and that is the one exception. -/
def stores (env : Env) : Declaration → Bool
  | .axiomDecl val => decide (val.name = sorryAxName) || storesConstant env val
  | .defnDecl val value _ => storesDefinition env val value
  | .thmDecl val _ => storesConstant env val
  | .opaqueDecl val _ => storesConstant env val
  | .indDecl block _ => storesConstants env block
  | .quotDecl _ val => storesConstant env val
/-- The same for a declaration that is read from a tree. -/
noncomputable def checkStored (env : Env) (tree : Val) : CheckM Unit :=
  match (dec tree : Option Declaration) with
  | none => .error (.invalid "this is no declaration")
  | some d => if enc d = tree then (if stores env d then .ok () else .error (.invalid "this is not stored")) else .error (.invalid "this is no declaration")

theorem checkStored_ok {env : Env} {tree : Val} (h : checkStored env tree = .ok ()) : ∃ d, enc d = tree ∧ stores env d = true := by
  unfold checkStored at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact ⟨_, ‹_›, ‹_›⟩
      · cases h
    · cases h
end Machine
