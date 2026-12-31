-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Keeps

/-!
# A judge in the place of the checker's core

A `Judge` answers the three questions of the core (weak head normal form, inferred type, equality)
in any way it likes: every answer must be a derivation of con-leche's rules, and a few answers must
fit to the answers of their parts.  Nothing says that it answers always.
-/
open ConLeche ConLeche.Rules

structure Judge where
  whnf : Env → Nat → Expr → CheckM Expr
  infer : Env → Nat → Expr → CheckM Expr
  equal : Env → Nat → Expr → Expr → CheckM Bool
  whnf_derived : ∀ {env d e e'}, whnf env d e = .ok e' → Red env d e e'
  infer_derived : ∀ {env d e t}, infer env d e = .ok t → Infer env .full d e t
  equal_derived : ∀ {env d a b}, equal env d a b = .ok true → DefEq env d a b

theorem Judge.whnf_scoped (J : Judge) {env d e e'} (wf : EnvWF env) (h : J.whnf env d e = .ok e') :
    (Expr.WScoped d e → Expr.WScoped d e') ∧
    (e.looseBVarsBounded 0 = true → e'.looseBVarsBounded 0 = true) ∧
    ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves :=
  ⟨fun w => ((Derived.scopedIn wf).1 (J.whnf_derived h) (S := fun _ => True) ⟨w, fun _ _ => trivial⟩).1,
    Derived.closed wf (J.whnf_derived h), Derived.leaves wf (J.whnf_derived h)⟩

theorem Judge.infer_scoped (J : Judge) {env d e t} (wf : EnvWF env) (h : J.infer env d e = .ok t)
    (w : Expr.WScoped d e) : Expr.WScoped d t ∧
    (e.looseBVarsBounded 0 = true → e.LeavesBounded → t.looseBVarsBounded 0 = true) ∧
    ∀ l ∈ t.fvarLeaves, l ∈ e.fvarLeaves :=
  have s := (Derived.scopedIn wf).2 (J.infer_derived h) (S := (· ∈ e.fvarLeaves)) ⟨w, fun _ hl => hl⟩
  ⟨s.1, fun hb hl => (Derived.closedType wf (J.infer_derived h) ⟨hb, hl⟩).1, s.2⟩

namespace Judged.ConLeche
variable (J : Judge)

def whnf (_ : CoreConfig) (_ : Bool) (env : Env) (d : Nat) (e : Expr) : CheckM Expr := J.whnf env d e
def inferTypeCore (_ : CoreConfig) (_ : Bool) (env : Env) (d : Nat) (e : Expr) : CheckM Expr :=
  J.infer env d e
def isDefEqCore (_ : CoreConfig) (_ : Bool) (env : Env) (d : Nat) (a b : Expr) : CheckM Bool :=
  J.equal env d a b
def ensureSortCore (cfg : CoreConfig) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    CheckM Level := do
  let w ← whnf J cfg eager env d e
  match w with
  | .sort u => pure u
  | _ => throw (.invalid "expected a sort")
/-- The two other entry points of the core are never asked: they have no answer. -/
def whnfCore (_ : Judge) (_ : CoreConfig) (_ : Bool) (_ : Env) (_ : Nat) (_ : Expr)
    (_ : Bool := false) : CheckM Expr := throw (.invalid "never asked")
def inferTypeIO (_ : Judge) (_ : CoreConfig) (_ : Bool) (_ : Env) (_ : Nat) (_ : Expr) :
    CheckM Expr := throw (.invalid "never asked")

end Judged.ConLeche
