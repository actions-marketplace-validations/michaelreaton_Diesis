/- Pairs.lean PER PART PARTS: a pool of small terms around the constants of Edge0, each constant with none to all of its arguments and more;
   every pair of them, of one type or not, is judged by the kernel of Lean. Output: the pool as definitions; stderr: names, terms, one row of verdicts each. -/
import Lean
import LeanExport.Basic
import Edge0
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
def main (args : List String) : IO UInt32 := do
  let [per, part, parts] := args.map String.toNat! | throw (IO.userError "PER PART PARTS")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Edge0 }] {}
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 4000 }
  let act : MetaM (Array Expr) := do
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
    -- projection functions with too few arguments to unfold, at two types
    let A := mkConst `E.A; let B := mkConst `E.B
    for n in [`E.S.le, `E.S.z, `E.K.get, `E.K.act] do for t in [A, B] do pool := pool.push (.app (mkConst n [.zero]) t)
    for n in [`E.Dep.car, `E.Dep.val] do for t in [A, B] do pool := pool.push (.app (mkConst n) t)
    for n in [`E.W.one, `E.W.two] do for t in [A, B] do for x in [`E.a, `E.a'] do pool := pool ++ #[mkApp2 (mkConst n) A t, mkApp3 (mkConst n) A t (mkConst x)]
    return pool
  let ((pool, _), _) ← (act.run' {} |>.run ctx { env := env }) |> fun x => do let r ← x.toIO (fun _ => IO.userError "meta"); return ((r.1, ()), ())
  let mut seen : Std.HashSet Expr := {}
  let mut good : Array Expr := #[]
  let mut full := env
  let mut ns := #[]
  let ill := 0
  let keep : Option (Std.HashSet Nat) := (← IO.getEnv "KEEP").map fun k => Std.HashSet.ofList ((k.splitOn ",").map (·.toNat!))
  let mut at_ := 0
  for x in pool do
    if seen.contains x || x.hasMVar || x.hasFVar || x.hasLevelMVar then continue
    seen := seen.insert x
    match Kernel.check env {} x with
    | .error _ => continue
    | .ok ty =>
      at_ := at_ + 1
      if let some k := keep then if !k.contains (at_ - 1) then continue
      let n := Name.num `t good.size
      let lps := (collectLevelParams {} x).params.toList
      match full.addDeclCore 0 1000 (.defnDecl { name := n, levelParams := lps, type := ty, value := x, hints := .abbrev, safety := .safe }) none (doCheck := false) with
      | .ok e => full := e; good := good.push x; ns := ns.push n
      | .error _ => continue
  IO.eprintln s!"pool {pool.size} kept {good.size}"
  if part == 0 then
    for h : i in [0:good.size] do IO.eprintln s!"TERM {i} {(toString good[i]).replace "\n" " "}"
    LeanExport.dumpEnv full (some ns.toList) []
  for i in [0:good.size] do
    if i % parts != part then continue
    let mut row := ""
    for y in good do
      row := row.push (match Kernel.isDefEq env {} good[i]! y with | .ok true => '1' | .ok false => '0' | .error _ => 'E')
    IO.eprintln s!"ROW {i} {row}"
  return 0
