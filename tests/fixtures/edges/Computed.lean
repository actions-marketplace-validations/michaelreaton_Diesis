/- Computed.lean: data computed from a proof, or holding one. Two calls `f p` and `f q` of one definition are equal by their arguments, for two
   proofs are equal. If `f` computes from the proof, one of the two can compute and the other be stuck, so what is made of them by a recursor, a
   quotient's `lift` or a function in a record need not be equal. Lean checks each equation, and it is exported unchecked under a name that tells the
   answer: `accepted.x` or `refused.x`. stderr: the names. From 4.38 on no recursor computes data from such a proof. There `Pack` is a structure
   with eta, and Lean accepts all the equations. -/
import Lean
import LeanExport.Basic
open Lean
def pi (A B : Expr) : Expr := .forallE `x A B .default
def fn (A b : Expr) : Expr := .lam `x A b .default
def c (n : Name) : Expr := mkConst n
def b (i : Nat) : Expr := .bvar i
def N := c `N
def P := c `P
/-- 4.38 and later: the kernel is told what kind of inductive type it is, and checks that. -/
def flags : Bool := by first
  | exact (let _ : InductiveType := { name := `x, type := .bvar 0, ctors := [] }; false)
  | exact true
def Pack := c `Pack
def Two := c `Two
def Has := c `Has
def l1 : Level := .succ .zero
def z := c `N.z
def s (e : Expr) := Expr.app (c `N.s) e
def h := c `h
def made := Expr.app (c `Pack.mk) (if flags then c `p else fn P h)
/-- Pack.rec into R with the result r. -/
def rc (R r p : Expr) := mkApp3 (mkConst `Pack.rec [l1]) (fn Pack R) (if flags then fn P (r.liftLooseBVars 0 1) else fn (pi P Pack) (fn (pi P R) (r.liftLooseBVars 0 2))) p
def nrec (a st u : Expr) := mkApp4 (mkConst `N.rec [l1]) (fn N N) a (fn N (fn N st)) u
def two (a b : Expr) := mkApp2 (c `Two.mk) a b
def has (a p : Expr) := mkApp2 (c `Has.mk) a p
def nn := pi N N
def Fun := c `Fun
def Q := c `Q
def rel := fn N (fn N (c `P))
def mkQ (a : Expr) := mkApp3 (mkConst `Quot.mk [l1]) N rel a
def lift (d : Expr) := mkApp6 (mkConst `Quot.lift [l1, l1]) N rel N (c `J2) (c `j2) d
/-- Definitions on proofs: name, type of the result, result. -/
def defs : List (Name × Expr × Expr) := [(`runZ, N, z), (`runS, N, s (c `x)), (`runV, N, c `x), (`runTwo, Two, two (c `x) (c `y)), (`runFn, nn, fn N (s (b 0))), (`runFnV, nn, c `K), (`runFun, Fun, .app (c `Fun.mk) (fn N (s (b 0)))), (`runQ, Q, mkQ (c `x))]
/-- What can be made of a value of a type. -/
def uses : Expr → List (String × (Expr → Expr))
  | .const `N _ => [("rec", fun d => nrec (c `y) (s (b 0)) d), ("recConst", fun d => nrec z z d), ("isZ", fun d => .app (c `isZ) d), ("isZrec", fun d => nrec (c `y) (b 0) (.app (c `isZ) d)),
      ("s", s), ("F", fun d => .app (c `K) d), ("inPair", fun d => .proj `Two 0 (two d z)), ("recOfRec", fun d => nrec (c `x) (s (b 0)) (nrec (c `y) (s (b 0)) d)),
      ("lam", fun d => .app (fn N (nrec (c `y) (s (b 0)) (b 0))) d), ("addVar", fun d => nrec (c `y) (.app (c `K) (b 0)) d)]
  | .const `Two _ => [("fst", fun d => .proj `Two 0 d), ("snd", fun d => .proj `Two 1 d), ("match", fun d => mkApp3 (mkConst `Two.rec [l1]) (fn Two N) (fn N (fn N (s (b 0)))) d),
      ("fstRec", fun d => nrec (c `y) (s (b 0)) (.proj `Two 0 d)), ("fstDef", fun d => .app (c `fst) d), ("eta", fun d => .proj `Two 0 (two (.proj `Two 0 d) (.proj `Two 1 d)))]
  | .const `Fun _ => [("read", fun d => .app (.proj `Fun 0 d) z), ("readRec", fun d => nrec (c `y) (s (b 0)) (.app (.proj `Fun 0 d) z)), ("readAsArg", fun d => .app (c `L) (.proj `Fun 0 d)), ("readVar", fun d => .app (.proj `Fun 0 d) (c `y))]
  | .const `Q _ => [("lift", lift), ("liftRec", fun d => nrec (c `y) (s (b 0)) (lift d)), ("liftDef", fun d => .app (c `useQ) d)]
  | .const `Has _ => [("data", fun d => .proj `Has 0 d), ("run", fun d => rc N (c `x) (.proj `Has 1 d)), ("runDef", fun d => .app (c `runV) (.proj `Has 1 d)), ("match", fun d => mkApp3 (mkConst `Has.rec [l1]) (fn Has N) (fn N (fn Pack (rc N (c `x) (b 0)))) d),
      ("useDef", fun d => .app (c `useHas) d), ("useDefRec", fun d => nrec (c `y) (s (b 0)) (.app (c `useHas) d)), ("var", fun d => .app (c `J) d)]
  | _ => [("app", fun d => .app d (c `y)), ("appRec", fun d => nrec (c `y) (s (b 0)) (.app d z)), ("twice", fun d => .app d (.app d (c `y))), ("arg", fun d => .app (c `L) d), ("useDef", fun d => .app (c `useFn) d),
      ("useDefRec", fun d => nrec (c `y) (s (b 0)) (.app (c `useFn) d)), ("eta", fun d => .app (fn N (.app (d.liftLooseBVars 0 1) (b 0))) z)]
/-- An inductive type. With `record` it is a structure, otherwise one with several constructors. -/
def ind (name : Name) (type : Expr) (ctors : List (Name × Expr)) (record := true) (params := 0) (us : List Name := []) (k := false) : Declaration :=
  let _ := (record, k)
  let ctors : List Constructor := ctors.map fun (n, t) => { name := n, type := t }
  .inductDecl us params [by first
    | exact { name, type, ctors }
    | exact { name, type, ctors, isImpredicative := false, isK := k, hasProjections := record, hasEta := record, hasLargeElim := true }] false
def main : IO UInt32 := do
  let mut env ← mkEmptyEnvironment
  let add (env : Environment) (d : Declaration) (check := true) : IO Environment := match env.addDeclCore 0 1000 d none (doCheck := check) with
    | .ok e => pure e
    | .error _ => throw (IO.userError s!"refused: {d.getNames}")
  let ax (n : Name) (t : Expr) : Declaration := .axiomDecl { name := n, levelParams := [], type := t, isUnsafe := false }
  let def_ (n : Name) (t v : Expr) : Declaration := .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe }
  let same (R : Expr) : Name := if R == N then `same else if R == Two then `sameTwo else if R == Has then `sameHas else if R == Fun then `sameFun else if R == Q then `sameQ else `sameFn
  let decls := [ind `N (mkSort l1) [(`N.z, N), (`N.s, nn)] false, ax `P (mkSort .zero), ax `p P, ind `Pack (mkSort .zero) [(`Pack.mk, pi (if flags then P else pi P Pack) Pack)],
    ind `Two (mkSort l1) [(`Two.mk, pi N (pi N Two))], ind `Has (mkSort l1) [(`Has.mk, pi N (pi Pack Has))], ind `Fun (mkSort l1) [(`Fun.mk, pi nn Fun)], ax `x N, ax `y N, ax `h Pack,
      ind `Eq (pi (.sort (.param `u)) (pi (b 0) (pi (b 1) (mkSort .zero)))) [(`Eq.refl, pi (.sort (.param `u)) (pi (b 0) (mkApp3 (mkConst `Eq [.param `u]) (b 1) (b 0) (b 0))))] false 2 [`u] true,
      .quotDecl,
      ax `J2 nn, ax `j2 (pi N (pi N (pi (mkApp2 rel (b 1) (b 0)) (mkApp3 (mkConst `Eq [l1]) N (.app (c `J2) (b 2)) (.app (c `J2) (b 1)))))),
      def_ `Q (mkSort l1) (mkApp2 (mkConst `Quot [l1]) N rel), ax `K nn, ax `J (pi Has N), ax `L (pi nn N)]
    ++ defs.map (fun (n, R, r) => def_ n (pi Pack R) (fn Pack (rc R r (b 0))))
    ++ [def_ `isZ nn (fn N (nrec z (s z) (b 0))), def_ `fst (pi Two N) (fn Two (.proj `Two 0 (b 0))), def_ `useFn (pi nn N) (fn nn (nrec (c `y) (b 0) (.app (b 0) z))),
      def_ `useQ (pi Q N) (fn Q (lift (b 0))),
      def_ `useHas (pi Has N) (fn Has (rc N (s (c `x)) (.proj `Has 1 (b 0))))]
    ++ [N, Two, Has, Fun, Q, nn].flatMap fun R => [ax (same R) (pi R (pi R (mkSort l1))), ax (.str (same R) "refl") (pi R (mkApp2 (c (same R)) (b 0) (b 0)))]
  for d in decls do env ← add env d
  let mut full := env
  let mut names := #[]
  -- the pairs of data: by a definition, one that holds the proof, one that holds the data
  let dp : List (String × Expr × Expr × Expr) := (defs.map fun (n, R, _) => (toString n, R, Expr.app (c n) h, Expr.app (c n) made))
    ++ [("has", Has, has (c `x) h, has (c `x) made), ("hasRun", Has, has (.app (c `runS) h) h, has (.app (c `runS) made) made),
      ("twoRun", Two, two (.app (c `runS) h) z, two (.app (c `runS) made) z), ("useHas", N, .app (c `useHas) (has (c `x) h), .app (c `useHas) (has (c `x) made)),
      ("lamHas", nn, fn N (.app (c `runS) h), fn N (.app (c `runS) made)), ("lamRunFn", nn, fn N (.app (.app (c `runFn) h) (b 0)), fn N (.app (.app (c `runFn) made) (b 0)))]
  let ask (n : String) (R l r : Expr) (inside : Expr → Expr := id) (value : Expr → Expr := id) (env : Environment) : Option Declaration × Bool :=
    let d := fun n => def_ n (inside (mkApp2 (c (same R)) l r)) (value (.app (c (.str (same R) "refl")) l))
    let ok := match env.addDeclCore 0 1000 (d `new) none with | .ok _ => true | .error _ => false
    (some (d (Name.str (.mkSimple (if ok then "accepted" else "refused")) n)), ok)
  for (n, R, a, a') in dp do
    let qs : List (String × Expr × Expr × Expr × Bool) := [(s!"{n}", R, a, a', false), (s!"{n}_turned", R, a', a, false), (s!"{n}_underAVariable", N, .app (b 0) a, .app (b 0) a', true)]
      ++ (uses R).flatMap fun (u, f) => [(s!"{n}_{u}", N, f a, f a', false), (s!"{n}_{u}_turned", N, f a', f a, false)]
    for (q, Q, l, r, var) in qs do
      let (d, _) := if var then ask q Q l r (pi (pi R N)) (fn (pi R N)) env else ask q Q l r id id env
      let some d := d | continue
      full ← add full d false
      names := names ++ d.getNames.toArray
  for n in names do IO.eprintln n
  LeanExport.dumpEnv full (some names.toList) []
  return 0
