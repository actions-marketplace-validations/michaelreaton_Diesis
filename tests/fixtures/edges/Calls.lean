/- Calls.lean MODE PER PART PARTS [accepted]: declarations around the edge constants whose arguments, results and bindings are well typed only if two
   types agree. MODE 0 closed terms, 1 terms with variables. The two terms of a pair have the same head, or are neighbours in the pool. Lean checks each
   declaration; all of them (or only the accepted ones) are exported unchecked. stderr: name, verdict, form and terms. -/
import Lean
import LeanExport.Basic
import Edge1
open Lean Meta
def cands : Array Expr := Id.run do
  let c := fun n => mkConst n
  let u0 := Level.zero; let u1 := Level.succ .zero
  let mut r := #[]
  for n in [`E.a, `E.a', `E.A, `E.B, `E.syn, `E.isyn, `E.p, `E.p', `E.P, `E.Q, `E.psyn, `E.q, `E.heq, `E.heq', `E.sA, `E.sB, `E.kA, `E.kA', `E.kB, `E.wA, `E.wB, `E.dA, `E.dB, `E.un, `E.un', `E.unB,
    `E.un2, `E.un2', `E.un3, `E.un3', `E.kk, `E.ki, `E.ki', `E.bo, `E.sb, `E.sb', `E.o2, `E.nl, `E.nl', `E.famA, `E.famB, `E.zB, `E.pr, `E.f, `E.px, `E.R, `E.R', `E.fr, `E.qx, `E.fu, `E.fu', `E.n0, `E.syna, `E.isyna] do r := r.push (c n)
  r := r ++ #[mkApp (c `E.f) (c `E.a), mkApp (c `E.hA) (c `E.p), mkApp (c `E.hA) (c `E.p'), mkApp (c `E.tA) (c `E.p), mkApp (c `E.px) (c `E.a), mkApp (c `E.FamA) (c `E.p),
    mkConst ``PUnit.unit [u1], mkConst ``PUnit.unit [u0], mkConst `E.pu [u1], mkConst `E.pu [u0], .lam `x (mkSort .zero) (.bvar 0) .default, .lam `x (c `E.A) (.bvar 0) .default, .lam `x (c `E.A) (c `E.P) .default,
    .lam `x (c `E.A) (mkApp (c `E.pr) (.bvar 0)) .default, .lam `x (c `E.A) (mkApp (c `E.f) (.bvar 0)) .default, .lam `x (c `E.A) (mkConst `E.p) .default, .lam `x (c `E.A) (c `E.p') .default,
    mkRawNatLit 0, mkRawNatLit 1, mkRawNatLit 2, c ``Nat.zero, mkApp (c ``Nat.succ) (mkRawNatLit 1), c `E.two, mkApp (c ``Nat.succ) (c `E.n0), c ``Bool.true, c ``Bool.false, (.lit (.strVal "")), (.lit (.strVal "a")),
    mkApp2 (mkConst ``Eq.refl [u1]) (c `E.A) (c `E.a), mkApp (mkConst `E.KK.mk) (c `E.A), mkApp (c `E.Un.mk) (c `E.A), mkApp (c `E.KI.mk) (c `E.A), mkSort u0, mkSort u1, c ``Nat, .forallE `x (c `E.A) (c `E.A) .default, c `E.arr]
  return r
partial def calls (e : Expr) (per : Nat) (seed : Nat) (acc : Array Expr) (loc : Array Expr := #[]) (wid : Nat := 3) : MetaM (Array Expr) := do
  if acc.size ≥ per then return acc
  let acc := acc.push e
  let .forallE _ d _ _ ← whnf (← inferType e) | return acc
  let mut acc := acc
  let mut k := 0
  let cl := cands
  let off := (seed * 31) % cl.size
  let cs := loc ++ (Array.range cl.size).map fun i => cl[(i + off) % cl.size]!
  for i in [0:cs.size] do
    if k ≥ wid then break
    let c := cs[i]!
    if ← (try isDefEq (← inferType c) d catch _ => pure false) then
      k := k + 1
      acc ← calls (.app e c) per (seed + i + 1) acc loc wid
  return acc
def names (env : Environment) : Array Name := Id.run do
  let mut r := #[]
  let mid := (env.getModuleIdx? `Edge0).get!
  for n in env.header.moduleData[mid]!.constNames do
    if n.isInternal || n.hasMacroScopes || (`E).isPrefixOf n == false then continue
    if ["wq","wR","wd","wn"].any (fun w => (n.toString.splitOn ("E." ++ w ++ "6")).length > 1) then continue
    if (n.toString.splitOn "wp").length > 1 || (n.toString.splitOn "wT").length > 1 || (n.toString.splitOn "wk6").length > 1 || (n.toString.splitOn "we6").length > 1 then continue
    let s := n.getString!
    if ["casesOn","recOn","noConfusion","noConfusionType","sizeOf_spec","injEq","inj","ctorIdx","ctorElim","ctorElimType","elim","toCtorIdx"].contains s || (n.toString.splitOn "sizeOf").length > 1 || (n.toString.splitOn "instSizeOf").length > 1 then continue
    r := r.push n
  return r.qsort (fun x y => x.toString < y.toString)
def wide : Array Expr := Id.run do
  let a := mkConst `E.a; let a' := mkConst `E.a'
  let mut r := #[]
  for n in [62, 63, 64, 65] do
    let row := fun (h : Expr) (d : Option Nat) => (List.range n).foldl (fun e i => .app e (if d == some i then a' else a)) h
    for d in [none, some 0, some 61, some (n-2), some (n-1)] do
      for x in [`E.p, `E.p'] do
        r := r.push (.app (row (mkConst (.str `E s!"wp{n}")) d) (mkConst x)); r := r.push (mkApp2 (row (mkConst (.str `E s!"wp{n}")) d) (mkConst x) a); r := r.push (mkApp2 (row (mkConst (.str `E s!"wp{n}")) d) (mkConst x) a')
        r := r.push (.app (row (mkConst (.str `E s!"wT{n}")) d) (mkConst x))
      r := r.push (row (mkConst (.str `E s!"wk{n}")) d)
      for x in [`E.p, `E.p'] do
        for h in ["wq", "wR", "wd"] do r := r.push (row (.app (mkConst (.str `E s!"{h}{n}")) (mkConst x)) d)
      for x in [`E.kA, `E.kA'] do r := r.push (.app (row (.app (mkConst (.str `E s!"wn{n}")) (if d == some 0 then a' else a)) d) (mkConst x))
      for x in [`E.kA, `E.kA'] do
        r := r.push (.app (row (mkConst (.str `E s!"wk{n}")) d) (mkConst x)); r := r.push (row (.app (mkConst (.str `E s!"we{n}")) (mkConst x)) d)
  return r
def closedPool {α : Type} (env : Environment) (per : Nat) (fin : Array Expr → Array Expr → MetaM α) : MetaM α := do
    let mut pool := wide
    let mut s := 0
    for n in names env do
      let some c := env.find? n | continue
      s := s + 1
      let k := c.levelParams.length
      let lv : List (List Level) := match k with
        | 0 => [[]]
        | 1 => [[.zero], [.succ .zero], [.param `u]]
        | 2 => [[.zero, .zero], [.succ .zero, .zero], [.zero, .succ .zero], [.param `u, .param `v]]
        | _ => [List.replicate k (.succ .zero)]
      for ls in lv do pool := pool ++ (← calls (mkConst n ls) (if k == 0 then per else (per + 1) / 2) s #[])
    let base := pool
    let mut i := 0
    for x in base do
      i := i + 1
      if i % 7 == 0 then
        let ty ← inferType x
        pool := pool.push (.app (.lam `y ty (.bvar 0) .default) x)
        if let .forallE n d _ bi ← whnf ty then pool := pool.push (.lam n d (.app x (.bvar 0)) bi)
      if i % 11 == 0 then
        let ty ← whnf (← inferType x)
        if let .const n us := ty.getAppFn then
          if let some (.inductInfo info) := env.find? n then if info.ctors.length == 1 && info.numIndices == 0 && !info.isRec then
            if !(← isProp ty) then
              let k ← getConstInfoCtor info.ctors.head!
              for j in [0:k.numFields] do pool := pool.push (.proj n j x)
              pool := pool.push (mkAppN (mkAppN (mkConst info.ctors.head! us) (ty.getAppArgs.extract 0 info.numParams)) ((Array.range k.numFields).map fun j => .proj n j x))
      if i % 13 == 0 then pool := pool.push (.lam `z (mkConst `E.P) x .default)
    fin #[] pool
def openPool {α : Type} (env : Environment) (per : Nat) (fin : Array Expr → Array Expr → MetaM α) : MetaM α := do
    let ty0 := mkSort (.succ .zero); let c := fun n => mkConst n
    let ctxTy : Array (Name × (Array Expr → Expr)) := #[(`t, fun _ => ty0), (`s, fun _ => ty0), (`k, fun v => mkApp (mkConst `E.K [.zero]) v[0]!), (`k2, fun v => mkApp (mkConst `E.K [.zero]) v[0]!), (`ks, fun v => mkApp (mkConst `E.K [.zero]) v[1]!),
      (`x, fun _ => c `E.A), (`y, fun _ => c `E.A), (`h, fun _ => c `E.P), (`h2, fun _ => c `E.P), (`hx, fun v => mkApp (c `E.pr) v[5]!), (`hx2, fun v => mkApp (c `E.pr) v[5]!), (`hy, fun v => mkApp (c `E.pr) v[6]!),
      (`u, fun v => mkApp (c `E.Un) v[0]!), (`u2, fun v => mkApp (c `E.Un) v[0]!), (`us, fun v => mkApp (c `E.Un) v[1]!), (`r, fun _ => mkSort .zero), (`hr, fun v => v[15]!), (`hr2, fun v => v[15]!), (`n, fun _ => c ``Nat), (`b, fun _ => mkApp2 (c `E.Both) (c `E.P) (c `E.Q)),
      (`kk, fun v => mkApp (c `E.KK) v[0]!), (`ki, fun v => mkApp2 (c `E.KI) (c `E.A) v[5]!), (`w, fun _ => mkApp (c `E.Sub2) (c `E.pr)), (`g, fun _ => .forallE `x (c `E.A) (mkApp (c `E.Un) (c `E.A)) .default), (`pu, fun _ => mkConst ``PUnit [.succ .zero]),
      (`a1, fun v => v[0]!), (`a2, fun v => v[0]!), (`e, fun v => mkApp3 (mkConst ``Eq [.succ .zero]) (c `E.A) v[5]! v[6]!), (`e2, fun v => mkApp3 (mkConst ``Eq [.succ .zero]) (c `E.A) v[5]! v[5]!),
      (`F, fun _ => .forallE `h (c `E.P) (.forallE `x (c `E.A) (c `E.A) .default) .default), (`G, fun _ => .forallE `h (c `E.P) (.forallE `x (c `E.A) ty0 .default) .default),
      (`T1, fun _ => .forallE `x (c `E.A) ty0 .default), (`un2, fun v => mkApp (c `E.Un2) v[0]!), (`un3, fun v => mkApp2 (c `E.Un3) v[0]! v[7]!), (`un4, fun v => mkApp2 (c `E.Un3) v[0]! v[8]!), (`sy, fun _ => c `E.syn), (`q0, fun _ => mkApp2 (mkConst ``Quot [.succ .zero]) (c `E.A) (c `E.R))]
    let rec go (i : Nat) (v : Array Expr) (k : Array Expr → MetaM α) : MetaM α := if h : i < ctxTy.size then withLocalDecl ctxTy[i].1 .default (ctxTy[i].2 v) fun x => go (i+1) (v.push x) k else k v
    go 0 #[] fun loc => do
    let mut pool := loc
    let mut s := 0
    for l in loc do
      s := s + 1
      pool := pool ++ (← calls l per s #[] loc 6)
    for n in names env do
      let some c := env.find? n | continue
      s := s + 1
      let k := c.levelParams.length
      let lv : List (List Level) := match k with
        | 0 => [[]]
        | 1 => [[.zero], [.succ .zero]]
        | 2 => [[.succ .zero, .zero]]
        | _ => [List.replicate k (.succ .zero)]
      for ls in lv do pool := pool ++ (← calls (mkConst n ls) (if k == 0 then per else (per + 1) / 2) s #[] loc 5)
    let base := pool
    let mut i := 0
    for x in base do
      i := i + 1
      if i % 7 == 0 then
        let ty ← inferType x
        pool := pool.push (.app (.lam `y ty (.bvar 0) .default) x)
        if let .forallE n d _ bi ← whnf ty then pool := pool.push (.lam n d (.app x (.bvar 0)) bi)
      if i % 11 == 0 then
        let ty ← whnf (← inferType x)
        if let .const n us := ty.getAppFn then
          if let some (.inductInfo info) := env.find? n then if info.ctors.length == 1 && info.numIndices == 0 && !info.isRec then
            if !(← isProp ty) then
              let k ← getConstInfoCtor info.ctors.head!
              for j in [0:k.numFields] do pool := pool.push (.proj n j x)
              pool := pool.push (mkAppN (mkAppN (mkConst info.ctors.head! us) (ty.getAppArgs.extract 0 info.numParams)) ((Array.range k.numFields).map fun j => .proj n j x))
      if i % 13 == 0 then pool := pool.push (.lam `z (mkConst `E.P) x .default)
    fin loc pool

structure Ask where
  name : Name
  type : Expr
  value : Expr
  text : String
  thm : Bool := false
def headOf (e : Expr) : String := match e.getAppFn with
  | .const n _ => toString n | .fvar i => toString i.name | .lam _ _ b _ => "lam " ++ toString b.getAppFn.isConst | .proj s i _ => s!"proj {s} {i}" | .sort _ => "sort" | .forallE .. => "pi" | .lit _ => "Nat.succ" | _ => "other"
partial def badLevels (e : Expr) (add : Bool) (at_ : Nat) : StateM Nat Expr := do match e with
  | .const n us => if us.isEmpty && !add then return e else
      let k ← get; set (k+1)
      if k == at_ then return .const n (if add then us ++ [.zero] else us.dropLast) else return e
  | .app f a => return .app (← badLevels f add at_) (← badLevels a add at_)
  | .lam n t b i => return .lam n (← badLevels t add at_) (← badLevels b add at_) i
  | .forallE n t b i => return .forallE n (← badLevels t add at_) (← badLevels b add at_) i
  | .proj n i x => return .proj n i (← badLevels x add at_)
  | e => return e
def fin (part parts : Nat) (loc pool : Array Expr) : MetaM (Array Expr × Array Ask) := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut seen : Std.HashSet Expr := {}
  let mut ts : Array (Expr × Expr × Level) := #[]
  for x in pool do
    if seen.contains x || x.hasMVar then continue
    seen := seen.insert x
    if loc.size > 0 && !x.hasFVar then continue
    if let .ok ty := Kernel.check env lctx x then
      if ty.hasMVar then continue
      if let .ok (.sort u) := (Kernel.check env lctx ty).bind (Kernel.whnf env lctx) then ts := ts.push (x, ty, u)
  let A := mkConst `E.A; let P := mkConst `E.P; let a := mkConst `E.a
  let w := fun (h : Name) (t : Expr × Expr × Level) => mkApp2 (mkConst h [t.2.2]) t.2.1 t.1
  let vs : Array Name := #[`E.Wr, `E.Wd, `E.WI, `E.WJ, `E.Wo]
  -- the axioms: an element of each type, and a function that takes one
  let mut ax := #[]
  for h : i in [0:ts.size] do
    for v in vs do
      ax := ax.push (← mkForallFVars loc (w v ts[i])); ax := ax.push (← mkForallFVars loc (.forallE `x (w v ts[i]) A .default))
  let el := fun (i v : Nat) => mkAppN (mkConst (.num (.num `el i) v) ((collectLevelParams {} (w vs[v]! ts[i]!)).params.toList.map .param)) loc
  let fn := fun (i v : Nat) => mkAppN (mkConst (.num (.num `fn i) v) ((collectLevelParams {} (w vs[v]! ts[i]!)).params.toList.map .param)) loc
  let hs := ts.map (headOf ·.1)
  let mut asks : Array Ask := #[]
  let mut k := 0
  let mut n := 0
  for i in [0:ts.size] do
    for j in [0:ts.size] do
      if !(hs[i]! == hs[j]! || (i + 7 * j) % 97 == 0) then continue
      k := k + 1
      if k % parts != part then continue
      let ti := ts[i]!; let tj := ts[j]!
      let g := fun (h : Name) => mkApp2 (mkConst h [ti.2.2]) ti.2.1 ti.1
      let r := (k / parts) % 5
      let r' := if (k / parts) % 11 < 9 then r else (r + 1) % 5
      let forms : Array (String × Expr × Expr × Bool) := #[
        ("id", .forallE `x (w vs[r']! tj) (w vs[r]! ti) .default, .lam `x (w vs[r']! tj) (.bvar 0) .default, false),
        ("fn", A, .app (fn i r) (el j r'), false),
        ("fnl", .forallE `x (w vs[r']! tj) A .default, .lam `x (w vs[r']! tj) (.app (fn i r) (.bvar 0)) .default, false),
        ("g1", A, .app (g `E.g1) (el j (if r' == 2 || r' == 3 then 0 else r')), false),
        ("g2", .forallE `y A A .default, mkApp2 (g `E.g2) a (el j 2), false),
        ("g3", A, .app (g `E.g3) (.lam `y A (el j 0) .default), false),
        ("g4", A, .app (g `E.g4) (.lam `y A (.lam `h (mkApp (mkConst `E.pr) (.bvar 0)) (el j 2) .default) .default), false),
        ("g5", .forallE `x (w `E.Wd tj) A .default, .lam `x (w `E.Wd tj) (.app (g `E.g5) (.bvar 0)) .default, false),
        ("g6", A, mkApp2 (g `E.g6) (el j 0) a, false),
        ("g7", P, mkApp2 (g `E.g7) (el j 0) (mkConst `E.p), true),
        ("g8", A, .app (g `E.g8) (el j 4), false),
        ("let", w vs[r]! ti, .letE `x (w vs[r]! ti) (el j r') (.bvar 0) false, false),
        ("mk", w `E.WI ti, w `E.WI.mk tj, false),
        ("mkJ", w `E.WJ ti, w `E.WJ.mk tj, false),
        ("mkl", .forallE `y A (w `E.WI ti) .default, .lam `y A (w `E.WI.mk tj) .default, false),
        ("loc", .forallE `g (.forallE `x (w vs[r]! ti) A .default) (.forallE `x (w vs[r']! tj) A .default) .default, .lam `g (.forallE `x (w vs[r]! ti) A .default) (.lam `x (w vs[r']! tj) (.app (.bvar 1) (.bvar 0)) .default) .default, false),
        ("eq", mkApp3 (mkConst ``Eq [ti.2.2]) ti.2.1 ti.1 tj.1, mkApp2 (mkConst ``Eq.refl [ti.2.2]) ti.2.1 ti.1, true),
        ("rec", A, mkAppN (mkConst `E.WI.rec [.succ .zero, ti.2.2]) #[ti.2.1, ti.1, .lam `z (w `E.WI ti) A .default, a, el j 2], false)]
      for (f, ty, va, th) in forms do
        asks := asks.push { name := .num `ask n, type := ← mkForallFVars loc ty, value := ← mkLambdaFVars loc va, thm := th && loc.size == 0, text := s!"{f} {vs[r]!} {vs[r']!} {ti.1} <== {tj.1}" }
        n := n + 1
  -- the constants themselves with arguments whose type has the right head
  let heads ← ts.mapM fun t => return headOf (← whnf t.2.1)
  for i in [0:ts.size] do
    let .forallE _ d b _ := (← whnf ts[i]!.2.1) | continue
    let hd := headOf (← whnf d); let hd' := headOf d
    for j in [0:ts.size] do
      if !(heads[j]! == hd || headOf ts[j]!.2.1 == hd' || (i + 11 * j) % 101 == 0) then continue
      if heads[j]! == hd && (hd == "E.A" || hd == "sort" || hd == "Nat") && (i + j) % 9 != 0 then continue
      k := k + 1
      if k % parts != part then continue
      asks := asks.push { name := .num `ask n, type := ← mkForallFVars loc (b.instantiate1 ts[j]!.1), value := ← mkLambdaFVars loc (.app ts[i]!.1 ts[j]!.1), text := s!"call {ts[i]!.1} <== {ts[j]!.1}" }
      n := n + 1
  -- constants with one universe too many or too few
  for i in [0:ts.size] do
    for add in [true, false] do for at_ in [0, 1, 2] do
      let x := ((badLevels ts[i]!.1 add at_).run 0).1
      if x == ts[i]!.1 then continue
      k := k + 1
      if k % parts != part then continue
      asks := asks.push { name := .num `ask n, type := ← mkForallFVars loc ts[i]!.2.1, value := ← mkLambdaFVars loc x, text := s!"levels {x}" }
      asks := asks.push { name := .num `ask (n+1), type := mkSort (.succ .zero), value := .app (.lam `z (← mkForallFVars loc ts[i]!.2.1) A .default) (← mkLambdaFVars loc x), text := s!"levels-arg {x}" }
      n := n + 2
  return (ax, asks)
def main (args : List String) : IO UInt32 := do
  let mode :: per :: part :: parts :: rest := args.map (fun s => s.toNat?.getD 1) | throw (IO.userError "MODE PER PART PARTS [accepted]")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Edge1 }] {}
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 4000 }
  let act : MetaM (Array Expr × Array Ask) := if mode == 0 then closedPool env per (fin part parts) else openPool env per (fin part parts)
  let ((ax, asks), _) ← (act.run' {} |>.run ctx { env := env }) |> fun x => x.toIO (fun e => IO.userError "meta")
  let mut full := env
  for h : i in [0:ax.size] do
    let n := Name.num (.num (if i % 2 == 0 then `el else `fn) (i / 10)) (i % 10 / 2)
    match full.addDeclCore 0 1000 (.axiomDecl { name := n, levelParams := (collectLevelParams {} ax[i]).params.toList, type := ax[i], isUnsafe := false }) none with
    | .ok e => full := e
    | .error _ => throw (IO.userError s!"axiom {n} {ax[i]}")
  let base := full
  let keep : Option (Std.HashSet String) := (← IO.getEnv "KEEP").map fun k => Std.HashSet.ofList (k.splitOn ",")
  let mut ns := #[]
  let mut yes := 0
  for q in asks do
    let lps := (collectLevelParams (collectLevelParams {} q.type) q.value).params.toList
    let d : Declaration := if q.thm then .thmDecl { name := q.name, levelParams := lps, type := q.type, value := q.value } else .defnDecl { name := q.name, levelParams := lps, type := q.type, value := q.value, hints := .abbrev, safety := .safe }
    let ok := match base.addDeclCore 0 1000 d none with | .ok _ => true | .error _ => false
    if ok then yes := yes + 1
    if (if let some k := keep then k.contains (toString q.name) else rest.isEmpty || ok) then
      match full.addDeclCore 0 1000 d none (doCheck := false) with
      | .ok e => full := e; ns := ns.push q.name; IO.eprintln s!"{q.name} {if ok then "accepted" else "refused"} {q.text.replace "\n" " "}"
      | .error _ => pure ()
  IO.eprintln s!"axioms {ax.size} asks {asks.size} accepted {yes}"
  LeanExport.dumpEnv full (some ns.toList) []
  return 0
