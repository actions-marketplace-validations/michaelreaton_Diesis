-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Depth
/-! Small steps the machine takes at once, as derivations of con-leche's rules. -/
open ConLeche ConLeche.Rules ConLeche.Expr
variable {env : Env}

/-- A term that passed the full typing has the same type in the cheap one. -/
theorem weaken : ∀ {g d e t}, Infer env g d e t → Infer env .io d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const h l => .const h l
  | _, _, _, _, .natLit h => .natLit h
  | _, _, _, _, .strLit h t => .strLit h t
  | _, _, _, _, .byteLit h t => .byteLit h t
  | _, _, _, _, .forallE i r j q => .forallE (weaken i) r (weaken j) q
  | _, _, _, _, .lam _ _ j => .lam (s := .bvar 0) (u := .zero) nofun nofun (weaken j)
  | _, _, _, _, .letE _ _ _ _ j => .letE (s := .bvar 0) (tv := .bvar 0) (u := .zero) nofun nofun nofun nofun (weaken j)
  | _, _, _, _, .app i r _ _ => .app (ta := .bvar 0) (weaken i) r nofun nofun
  | _, _, _, _, .proj i r a b c e f => .proj (weaken i) r a b c e f

/-- Both sides reduce, the reducts are equal. -/
theorem eqRed {d a a' b b'} (r : Red env d a a') (q : Red env d b b') (h : DefEq env d a' b') : DefEq env d a b :=
  .redL r (.symm (.redL q (.symm h)))

theorem spineFn {d} : ∀ {as : List Expr} {f f' : Expr}, Red env d f f' → Red env d (mkAppN f as) (mkAppN f' as)
  | [], _, _, h => h
  | a :: as, f, f', h => spineFn (as := as) (f := .app f a) (f' := .app f' a) (.appFn h)

/-- `n` lambdas. -/
def lamN : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => .lam t (lamN ts b)
/-- The substitution of one argument after the other, as the rule book does it. -/
def peel : List Expr → Expr → Expr
  | [], b => b
  | a :: as, .lam _ b => peel as (b.instantiate1 a)
  | a :: as, f => mkAppN f (a :: as)

/-- Many beta steps in one. -/
theorem betas {d} : ∀ (as : List Expr) (f : Expr), Red env d (mkAppN f as) (peel as f)
  | [], _ => .refl
  | a :: as, .lam t b => .trans (spineFn (as := as) (f := .app (.lam t b) a) .beta) (betas as (b.instantiate1 a))
  | _ :: _, .bvar _ | _ :: _, .fvar .. | _ :: _, .sort _ | _ :: _, .const .. | _ :: _, .app .. | _ :: _, .forallE .. | _ :: _, .letE ..
  | _ :: _, .lit _ | _ :: _, .proj .. => .refl
#print axioms weaken
#print axioms betas
#print axioms eqRed
