/- Arguments.lean: calls whose argument has nearly the type that the function wants. Lean checks each one, and it is exported unchecked
   under a name that tells the answer: `accepted.x` or `refused.x`. stderr: the names.
   `run x` stands for `Pack.rec (fun _ _ => v) x`. Two proofs x and y are equal, so `run x = run y` holds if both are variables or
   constants. `run (mk _)` computes to `v`, and `run h` is stuck, so `run h = run (mk _)` is refused where the rule is not asked on the way.
   From 4.38 on no recursor computes data from a proof that is not a structure with eta. There `Pack` is such a structure, `run h` computes to
   `v` too, and most of these calls are accepted. -/
import Lean
import LeanExport.Basic
open Lean

def c (n : Name) : Expr := mkConst n
def b (i : Nat) : Expr := .bvar i
/-- 4.38 and later: the kernel is told what kind of inductive type it is, and checks that. -/
def flags : Bool := by first
  | exact (let _ : InductiveType := { name := `x, type := .bvar 0, ctors := [] }; false)
  | exact true
def pi (A B : Expr) : Expr := .forallE `x A B .default
def fn (A b : Expr) : Expr := .lam `x A b .default
def type : Expr := mkSort (.succ .zero)
def P := c `P
def Pack := c `Pack
def E := c `E
def h := c `h
/-- A second proof of `Pack`, made with the constructor. -/
def made := mkApp (c `Pack.mk) (if flags then c `p else fn P h)
/-- `Pack.rec` without the proof, for a result `r : R`. -/
def recursor (u : Level) (R r : Expr) := mkApp2 (mkConst `Pack.rec [u]) (fn Pack R) (if flags then fn P r else fn (pi P Pack) (fn (pi P R) r))
def rec_ (x : Expr) : Expr := .app (recursor (.succ .zero) (c `T) (c `v)) x
def D (x : Expr) := mkApp (c `D) x
def Box (x : Expr) := mkApp (c `Box) x
def step (y q : Expr) := mkApp2 (c `step) y q
def open_ (x z : Expr) := mkApp2 (c `open) x z
/-- A function on `Pack` that is a lambda, and one that is a constant. -/
def family := fn Pack (D (rec_ (b 0)))
def toType := pi Pack type
/-- A type computed from a proof: `E` for `mk _`, stuck for `h`. -/
def typeOf : Expr := recursor (.succ (.succ .zero)) type E
def first (x : Expr) : Expr := .proj `Two 0 x

def axioms : List (Name × Expr) := [
  (`T, type), (`v, c `T), (`w, c `T), (`D, pi (c `T) type), (`E, type), (`e, E), (`h, Pack), (`Box, pi E type), (`both, pi E (pi E E)),
  -- `step y q` is well typed if `q : D (run y)`. `open x z` wants `z : Box x`.
  (`step, pi Pack (pi (D (rec_ (b 0))) E)), (`open, pi E (pi (Box (b 0)) E)), (`ofh, D (rec_ h)), (`ofmade, D (rec_ made)),
  (`boxed, pi Pack (pi Pack (pi (D (rec_ (b 1))) (Box (step (b 1) (b 0)))))),
  (`other, pi Pack (pi Pack (pi (D (rec_ (b 1))) E))),
  (`boxedBy, pi (pi Pack (pi Pack (pi (D (rec_ (b 0))) E))) (Box (mkApp3 (b 0) h made (c `ofmade)))),
  (`redex, mkApp3 (fn Pack (fn Pack (fn (D (rec_ (b 1))) (Box (step (b 1) (b 0)))))) h made (c `ofh)),
  -- `take F q z` wants `z : F q`, and `give F p : F p`.
  (`Family, toType), (`take, pi toType (pi Pack (pi (mkApp (b 1) (b 0)) E))), (`give, pi toType (pi Pack (mkApp (b 1) (b 0)))),
  (`takeD, pi (c `T) (pi (D (b 0)) E)), (`giveD, pi (c `T) (D (b 0))),
  (`stepType, pi Pack (pi (Expr.app typeOf (b 0)) E)), (`ofhType, Expr.app typeOf h),
  (`two, c `Two), (`offirst, D (rec_ (first (c `two)))),
  (`Wrap, pi type type), (`takeWrap, pi type (pi (mkApp (c `Wrap) (b 0)) E))]
/-- With `run` as a definition: `D (run h)` is found equal to `D (run (mk _))`, that to `D v`, and the first not to the last. -/
def left := D (mkApp (c `run) h)
def middle := D (mkApp (c `run) made)
def right := D (c `v)
def more : List (Name × Expr) := [(`inLeft, mkApp (c `Wrap) left), (`inMiddle, mkApp (c `Wrap) middle)]
def leveled : List (Name × Expr) :=
  let S := mkConst `S [.param `u]
  [(`S, .sort (.succ (.param `u))), (`giveS, pi E S), (`takeS, pi E (pi S E))]

def calls : List (String × Expr) :=
  let boxed := mkApp3 (c `boxed) h made (c `ofh)
  let boxed' := mkApp3 (c `boxed) made made (c `ofmade)
  let other := mkApp3 (c `other) h made (c `ofmade)
  let take (F p q : Expr) := mkApp3 (c `take) F q (mkApp2 (c `give) F p)
  let takeD (x y : Expr) := mkApp2 (c `takeD) y (mkApp (c `giveD) x)
  let takeWrap (X z : Expr) := mkApp2 (c `takeWrap) X z
  let takeS (l m : Level) := mkApp2 (mkConst `takeS [m]) (c `e) (mkApp (mkConst `giveS [l]) (c `e))
  let both (x y : Expr) := mkApp2 (c `both) x y
  let lm := takeWrap middle (c `inLeft); let mr := takeWrap right (c `inMiddle); let lr := takeWrap right (c `inLeft)
  let takeOf (p q : Expr) := mkApp3 (c `take) (b 0) q (mkApp2 (c `give) (b 0) p)
  let taken := takeOf h made
  let byVariable (p q : Expr) := mkApp (fn toType (takeOf p q)) family
  [ -- The type of a well typed call holds a call that is not well typed.
    ("inside_a_type", mkApp4 (fn Pack (fn Pack (fn (D (rec_ (b 1))) (fn (Box (step (b 1) (b 0))) (c `e))))) h made (c `ofh) boxed),
    ("on_its_own", step made (c `ofh)),
    ("beside_the_type", open_ (step made (c `ofh)) boxed),
    ("beside_the_type_same_proof", open_ (step made (c `ofmade)) boxed'),
    ("function_on_its_own", other),
    ("function_inside_a_type", mkApp2 (fn (pi Pack (pi Pack (pi (D (rec_ (b 0))) E))) (fn (Box (mkApp3 (b 0) h made (c `ofmade))) (c `e))) (c `other) (mkApp (c `boxedBy) (c `other))),
    ("function_beside_the_type", open_ other (mkApp (c `boxedBy) (c `other))),
    ("beside_a_redex", open_ (step made (c `ofh)) (c `redex)),
    -- The two types have the same text, or the same head, and other values.
    ("lambda_applied_to_two_proofs", take family h made),
    ("lambda_applied_to_two_proofs_turned", take family made h),
    ("lambda_applied_to_one_proof", take family h h),
    ("constant_applied_to_two_proofs", take (c `Family) h made),
    ("variable_applied_to_two_proofs", byVariable h made),
    ("let_variable_applied_to_two_proofs", .letE `F toType family taken false),
    ("recursor_applied_to_two_proofs", take typeOf h made),
    ("type_computed_from_two_proofs", mkApp2 (c `stepType) made (c `ofhType)),
    ("type_computed_from_one_proof", mkApp2 (c `stepType) h (c `ofhType)),
    ("two_uses_in_one_call", both (byVariable h made) (step made (c `ofh))),
    ("variable_applied_to_a_theorem", byVariable h (c `named)), ("theorem_for_the_proof", step (c `named) (c `ofh)),
    ("variable_applied_to_two_projections", byVariable (first (c `two)) (first (c `pair))), ("projection_for_the_proof", step (first (c `pair)) (c `offirst)),
    ("one_text_two_values", takeD (c `w) (c `v)),
    ("one_text_one_value", takeD (c `v) (c `v)),
    ("one_text_two_levels", takeS (.succ .zero) .zero),
    ("one_text_one_level", takeS (.max (.succ .zero) .zero) (.succ .zero)),
    -- Three types in a row, and only neighbours are found equal. The first call must not help the second.
    ("left_as_middle", lm), ("middle_as_right", mr), ("left_as_right", lr),
    ("neighbours_in_one_call", both lm mr), ("neighbours_then_left_as_right", both (both lm mr) lr), ("left_as_right_then_neighbours", both lr (both lm mr))]

/-- An inductive proposition with one constructor. -/
def inductive_ (name : Name) (constructor : Expr) : InductiveType :=
  let type := mkSort .zero
  let ctors : List Constructor := [{ name := .str name "mk", type := constructor }]
  by first
    | exact { name, type, ctors }
    | exact { name, type, ctors, isImpredicative := false, isK := false, hasProjections := true, hasEta := true, hasLargeElim := true }

def main : IO UInt32 := do
  let mut env ← mkEmptyEnvironment
  let add (env : Environment) (d : Declaration) (check := true) : IO Environment := match env.addDeclCore 0 1000 d none (doCheck := check) with
    | .ok e => pure e
    | .error _ => throw (IO.userError s!"refused: {d.getNames}")
  let assume (env : Environment) (us : List Name) (n : Name) (t : Expr) := add env (.axiomDecl { name := n, levelParams := us, type := t, isUnsafe := false })
  env ← assume env [] `P (mkSort .zero)
  env ← assume env [] `p P
  env ← add env (.inductDecl [] 0 [inductive_ `Pack (pi (if flags then P else pi P Pack) Pack)] false)
  env ← add env (.inductDecl [] 0 [inductive_ `Two (pi Pack (pi Pack (c `Two)))] false)
  for (n, t) in axioms do env ← assume env [] n t
  env ← add env (.thmDecl { name := `named, levelParams := [], type := Pack, value := made })
  env ← add env (.thmDecl { name := `pair, levelParams := [], type := c `Two, value := mkApp2 (c `Two.mk) made made })
  env ← add env (.defnDecl { name := `run, levelParams := [], type := pi Pack (c `T), value := fn Pack (rec_ (b 0)), hints := .regular 1, safety := .safe })
  for (n, t) in more do env ← assume env [] n t
  for (n, t) in leveled do env ← assume env [`u] n t
  let mut full := env
  let mut names := #[]
  for (what, call) in calls do
    let d (n : Name) : Declaration := .defnDecl { name := n, levelParams := [], type := E, value := call, hints := .abbrev, safety := .safe }
    let ok := match env.addDeclCore 0 1000 (d `new) none with | .ok _ => true | .error _ => false
    let name := Name.mkStr (if ok then `accepted else `refused) what
    full ← add full (d name) false
    names := names.push name
    IO.eprintln name
  LeanExport.dumpEnv full (some names.toList) []
  return 0
