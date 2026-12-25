/- Domains.lean MODE PER PART PARTS [accepted]: calls of functions with a binder whose type is a family of Edge2 over earlier binders, given an element of
   the family at other arguments, or of another family of the same arguments. MODE 0 closed calls, 1 calls under binders. Output as Calls.lean. -/
import Lean
import LeanExport.Basic
import Edge2
open Lean Meta
def c (s : String) : Expr := mkConst (.str `E s)
def beta (t x : Expr) : Expr := .app (.lam `z t (.bvar 0) .default) x
def cands (loc : Array Expr) : Array Expr :=
  loc ++ #[c "a", c "a'", mkApp (c "f") (c "a"), c "p", c "p'", c "q", mkApp (c "hA") (c "p"), mkApp (c "hA") (c "p'"), beta (c "A") (c "a"), mkApp (c "tA") (c "p"),
    c "P", c "Q", c "A", c "B", mkApp (c "px") (c "a"), mkApp (c "px") (c "a'"), mkApp (c "kget1") (c "A") |> (mkApp · (c "kA")), c "kA"]
     ++ (loc.map fun l => mkApp (c "f") l) ++ (loc.map fun l => mkApp (c "px") l) ++ (loc.map fun l => mkApp (c "hA") l)
partial def tuples (ty : Expr) (cs : Array Expr) (wid : Nat) (cur : Array Expr) (out : Array (Array Expr)) (most : Nat) : MetaM (Array (Array Expr)) := do
  if out.size ≥ most then return out
  let .forallE _ d b _ := ty | return out.push cur
  let mut out := out
  let mut k := 0
  for x in cs do
    if k ≥ wid then break
    let ok ← (try let t ← inferType x; isDefEq t d catch _ => pure false)
    if ok then
      k := k + 1
      out ← tuples (b.instantiate1 x) cs wid (cur.push x) out most
  return out
/-- The wide families: a proof and equal values but for one place, and the last values. -/
def wideTuples (n : Nat) (front : Bool) (loc : Array Expr) : Array (Array Expr) := Id.run do
  let xs := if loc.size > 0 then #[loc[2]!, loc[3]!] else #[c "a", c "a'"]
  let ps := if loc.size > 0 then #[loc[0]!, loc[1]!] else #[c "p", c "p'"]
  let mut r := #[]
  for p in ps do for d in [none, some 0, some 60, some 61, some (n-2), some (n-1), some n] do
    let row := (Array.range n).map fun i => if d == some i then xs[1]! else xs[0]!
    r := r.push (if front then #[p] ++ row else row ++ #[p, if d == some n then xs[1]! else xs[0]!])
  return r
structure Ask where
  type : Expr
  value : Expr
  text : String
def wraps : Array (String × (Expr → Expr)) := #[("", id), ("Un ", fun t => .app (c "Un") t), ("out ", fun t => .app (mkConst ``outParam [.succ .zero]) t),
  ("A->", fun t => .forallE `z (c "A") t .default), ("Eq ", fun t => mkApp3 (mkConst ``Eq [.succ (.succ .zero)]) (mkSort (.succ .zero)) t t), ("K ", fun t => .app (mkConst `E.K [.zero]) t)]
def main (args : List String) : IO UInt32 := do
  let mode :: per :: part :: parts :: rest := args.map (fun s => s.toNat?.getD 1) | throw (IO.userError "MODE PER PART PARTS [accepted]")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Edge2 }] {}
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 8000 }
  let small := #["T1","T2","T3","T4","T5","T6","T7","T8","T9","TX","TO","TD","TE","TG","TK","wR62","wR63"]
  let wide := #[62,63,64,65].flatMap fun n => #[(s!"TPi{n}", n, true), (s!"TPx{n}", n, true), (s!"TQi{n}", n, false), (s!"TQx{n}", n, false)]
  let keep : Option (Std.HashSet Nat) := (← IO.getEnv "KEEP").map fun k => Std.HashSet.ofList ((k.splitOn ",").map (·.toNat!))
  let act (loc : Array Expr) : MetaM (Array (Name × Expr) × Array Ask) := do
    let cs := cands loc
    -- a family, its telescope, and tuples of arguments
    let mut fams : Array (Expr × Expr × Array (Array Expr)) := #[]
    for s in small do
      if s.startsWith "w" then continue
      let some ci := env.find? (.str `E s) | throwError s
      for us in (if ci.levelParams.isEmpty then [[]] else [[Level.zero], [.succ .zero], [.succ (.succ .zero)]]) do
        fams := fams.push (mkConst ci.name us, ci.type.instantiateLevelParams ci.levelParams us, ← tuples (ci.type.instantiateLevelParams ci.levelParams us) cs 3 #[] #[] per)
    for (s, n, front) in wide do
      let some ci := env.find? (.str `E s) | throwError s
      fams := fams.push (mkConst ci.name, ci.type, wideTuples n front loc)
    let mut ax := #[]
    let mut asks := #[]
    let mut k := 0
    for h : fi in [0:fams.size] do
      let (T, ty, tup) := fams[fi]
      let wideF := tup.size > 0 && tup[0]!.size > 20
      let prop := (← forallTelescope ty fun _ r => pure r).isProp
      for h2 : wi in [0:wraps.size] do
        let (wn, w) := wraps[wi]
        if prop && wn != "" && wn != "A->" then continue
        if wideF && wi > 2 then continue
        -- how the binder type names the earlier ones: as they are, the last one under a function, the last one a constant
        for tr in [0, 1, 2, 3] do
          if wideF && tr > 1 then continue
          let shape := fun (xs : Array Expr) => Id.run do
            let l := xs.back!
            let lastA := (match T.constName!.getString! with | "T5" => true | "T8" => false | _ => true)
            let l' := if !lastA then l else if tr == 1 then mkApp (c "f") l else if tr == 2 then beta (c "A") l else if tr == 3 then mkApp2 (c "kget1") (c "A") (mkApp2 (mkConst `E.K.mk [.zero]) (c "A") l |> fun e => .app e (c "f")) else l
            return w (mkAppN T (xs.pop.push l'))
          let extra := if wi % 2 == 0 then 0 else 1
          for form in [0, 1, 2] do
            if wideF && form == 2 then continue
            let use ← forallTelescope ty fun xs _ => do
              let dom := shape xs
              withLocalDecl `n .default (c "A") fun n => withLocalDecl `m .default dom fun m => withLocalDecl `m2 .default dom fun m2 => do
                let bs := xs ++ (if extra == 1 then #[n] else #[]) ++ #[m] ++ (if form == 2 then #[m2] else #[])
                return (← mkForallFVars bs (c "A"), ← mkLambdaFVars bs (c "a"))
            let un : Name := .num (.num (.num (.num `use fi) wi) tr) form
            let useE := if form == 1 then use.2 else mkConst un
            if form != 1 then ax := ax.push (un, use.1)
            for h3 : i in [0:tup.size] do
              if wideF && i % 2 == 1 && form == 1 then continue
              -- elements of the same family, and of those with the same arguments
              for h4 : gi in [0:fams.size] do
                let (G, gty, gtup) := fams[gi]
                if gi != fi && (gty != ty || (gi + i + tr) % 3 != 0) then continue
                for h5 : j in [0:gtup.size] do
                  k := k + 1
                  let here := match keep with | some s => s.contains k | none => k % parts == part
                  if !here then continue
                  let args := tup[i]; let args' := gtup[j]
                  let et := Id.run do
                    let l := args'.back!
                    let l' := if T.constName!.getString! == "T8" then l else if tr == 1 then mkApp (c "f") l else if tr == 3 && k % 2 == 0 then beta (c "A") l else l
                    return w (mkAppN G (args'.pop.push l'))
                  let en : Name := .num (.num `el fi) k
                  ax := ax.push (en, ← mkForallFVars loc et)
                  let el := mkAppN (mkConst en) loc
                  let call := mkAppN useE (args ++ (if extra == 1 then #[c "a"] else #[]) ++ #[el])
                  let call ← if form == 2 then do
                      let en2 : Name := .num (.num `el2 fi) k
                      ax := ax.push (en2, ← mkForallFVars loc (shape args)); pure (.app (mkAppN useE (args ++ (if extra == 1 then #[c "a"] else #[]) ++ #[mkAppN (mkConst en2) loc])) el)
                    else pure call
                  asks := asks.push { type := ← mkForallFVars loc (c "A"), value := ← mkLambdaFVars loc call, text := s!"{wn}{tr}{form} {T.constName!} {if wideF then s!"#{i}" else toString args} <== {G.constName!} {if wideF then s!"#{j}" else toString args'}" }
    return (ax, asks)
  let run : MetaM (Array (Name × Expr) × Array Ask) := if mode == 0 then act #[] else
    withLocalDecl `h .default (c "P") fun h => withLocalDecl `h2 .default (c "P") fun h2 => withLocalDecl `x .default (c "A") fun x => withLocalDecl `y .default (c "A") fun y => do
      act #[h, h2, x, y]
  let ((ax, asks), _) ← (run.run' {} |>.run ctx { env := env }) |> fun x => x.toIO (fun e => IO.userError "meta")
  let mut full := env
  for (n, t) in ax do
    match full.addDeclCore 0 1000 (.axiomDecl { name := n, levelParams := (collectLevelParams {} t).params.toList, type := t, isUnsafe := false }) none with
    | .ok e => full := e
    | .error _ => throw (IO.userError s!"axiom {n} {t}")
  let base := full
  let mut ns := #[]
  let mut yes := 0
  let mut at_ := 0
  for q in asks do
    let name := Name.num `ask at_
    at_ := at_ + 1
    let d : Declaration := .defnDecl { name := name, levelParams := [], type := q.type, value := q.value, hints := .abbrev, safety := .safe }
    let ok := match base.addDeclCore 0 1000 d none with | .ok _ => true | .error _ => false
    if ok then yes := yes + 1
    if rest.isEmpty || ok then
      match full.addDeclCore 0 1000 d none (doCheck := false) with
      | .ok e => full := e; ns := ns.push name; IO.eprintln s!"{name} {if ok then "accepted" else "refused"} {q.text.replace "\n" " "}"
      | .error _ => pure ()
  IO.eprintln s!"axioms {ax.size} asks {asks.size} accepted {yes}"
  LeanExport.dumpEnv full (some ns.toList) []
  return 0
