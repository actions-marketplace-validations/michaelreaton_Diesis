-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import NewRunner
import ComparedNumbers
import Program

/-!
# The tables of the assembly

The machine takes its program from tables in its own assembly. They are read from the compiled code like everything else. Here is what it takes to compare them with the program, and that the compiled methods put them together.
-/
open Lean Meta Dotnet
namespace Machine
open Loop (natsOf)

def allNats (ts : List (Array (BitVec 32))) : List Nat := (ts.map natsOf).flatten

theorem natsOf_list (l : List (BitVec 32)) : natsOf l.toArray = l.map BitVec.toNat := by simp [natsOf]
theorem natsOf_append {a b : Array (BitVec 32)} {l k : List Nat} (h : natsOf a = l) (h' : natsOf b = k) : natsOf (a.append b) = l ++ k := by
  subst h h'; show List.map _ (a ++ b).toList = _; simp [natsOf]
theorem allNats_cons {a : Array (BitVec 32)} {ts : List (Array (BitVec 32))} {l k : List Nat} (h : natsOf a = l) (h' : allNats ts = k) : allNats (a :: ts) = l ++ k := by
  subst h h'; rfl

/-- No table is longer than a loop over `int` can count. -/
def Short (ts : List (Array (BitVec 32))) : Prop := ∀ t ∈ ts, t.size ≤ 1024
theorem Short.nil : Short [] := fun _ h => nomatch h
theorem Short.next {a : Array (BitVec 32)} {ts : List (Array (BitVec 32))} {n : Nat} (h : a.size = n) (few : Nat.ble n 1024 = true) (rest : Short ts) : Short (a :: ts) := by
  intro t there
  rcases List.mem_cons.mp there with is | there
  · subst is h; exact Nat.le_of_ble_eq_true few
  · exact rest t there
theorem size_list {l : List (BitVec 32)} {n : Nat} (h : l.length = n) : l.toArray.size = n := h
theorem size_append {a b : Array (BitVec 32)} {n k all : Nat} (h : a.size = n) (h' : b.size = k) (sum : n + k = all) : (a.append b).size = all := by
  subst h h' sum; exact Array.size_append

/-- Tables and functions with the same numbers. -/
inductive Same : List (Array (BitVec 32)) → List (List Nat) → Prop
  | nil : Same [] []
  | next {t ts f fs} : allNats t = f.flatten → Same ts fs → Same (t ++ ts) (f ++ fs)

theorem Same.eq {ts fs} (h : Same ts fs) : allNats ts = fs.flatten := by
  induction h with
  | nil => rfl
  | next e _ ih => rw [List.flatten_append, ← e, ← ih]; simp [allNats]

def tableName (t : Nat) : Name := `Compiled.Diesis.Largo.CheckedProgram ++ Name.mkSimple s!"s_table{"".pushn '0' (3 - (toString t).length) ++ toString t}"
def nameOf (what : String) (i : Nat) : Name := `Machine ++ Name.mkSimple s!"{what}_{i}"

partial def listOf (e : Expr) : MetaM (List Expr) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return a :: (← listOf l)
  | _ => throwError "no list: {e}"

/-- How many numbers a table has, and the proof. -/
partial def sizeProof (e : Expr) : MetaM (Nat × Expr) := do
  let same (n : Nat) (e : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl (mkRawNatLit n)) (← mkEq e (mkRawNatLit n))
  match e.getAppFnArgs with
  | (``Array.append, #[_, a, b]) =>
    let (n, p) ← sizeProof a
    let (k, q) ← sizeProof b
    return (n + k, ← mkAppM ``size_append #[p, q, ← same (n + k) (← mkAppM ``HAdd.hAdd #[mkRawNatLit n, mkRawNatLit k])])
  | (``List.toArray, #[_, l]) =>
    let n := (← listOf l).length
    return (n, ← mkAppM ``size_list #[← same n (← mkAppM ``List.length #[l])])
  | _ => throwError "no table: {e}"

/-- The numbers of a table as a list, and the proof that they are. -/
partial def natsProof (e : Expr) : MetaM (Expr × Expr) := do
  match e.getAppFnArgs with
  | (``Array.append, #[_, a, b]) =>
    let (l, p) ← natsProof a
    let (k, q) ← natsProof b
    return (← mkAppM ``HAppend.hAppend #[l, k], ← mkAppM ``natsOf_append #[p, q])
  | (``List.toArray, #[_, l]) => return (← mkAppM ``List.map #[mkApp (mkConst ``BitVec.toNat) (mkNatLit 32), l], ← mkAppM ``natsOf_list #[l])
  | _ => throwError "no table: {e}"

/-- The numbers of a table. -/
partial def tableNumbers (e : Expr) : MetaM (Array Nat) := do
  match e.getAppFnArgs with
  | (``Array.append, #[_, a, b]) => return (← tableNumbers a) ++ (← tableNumbers b)
  | (``List.toArray, #[_, l]) => return (← (← listOf l).mapM fun x => do
      let some ⟨_, n⟩ ← getBitVecValue? x | throwError "no number: {x}"
      return n.toNat).toArray
  | _ => throwError "no table: {e}"

/-- The tables that a method puts together. That they are these ones, in this order, is what `chained` proves. -/
def tablesOf (method : String) : MetaM (Array Name) := do
  let folder := `Compiled.Diesis.Largo.CheckedProgram
  let some v := (← getConstInfo (folder ++ Name.mkSimple method)).value? | throwError "no value"
  let mut tables := #[]
  for a in v.getUsedConstants do
    if a.getString!.startsWith "AddFrom" then
      let some v := (← getConstInfo a).value? | throwError "no value"
      tables := tables ++ v.getUsedConstants.filter (·.getString!.startsWith "s_table")
  return tables.qsort (·.getString! < ·.getString!)
def numbersOf (table : Name) : MetaM (Array Nat) := do
  let some v := (← getConstInfo table).value? | throwError "no value"
  tableNumbers v

def addChecked (d : Declaration) : MetaM Unit := do
  match (← getEnv).addDeclCore 0 0 d none with
  | .ok env => setEnv env
  | .error e => throwError (e.toMessageData {})
def nats : Expr := mkApp (.const ``List [.zero]) (mkConst ``Nat)
def tableType : Expr := mkApp (.const ``Array [.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 32))

/-- The numbers as a list with a name. -/
def addNumbers (name : Name) (numbers : Array Nat) : MetaM Unit := do
  addChecked <| .defnDecl { name, levelParams := [], type := nats, value := ← mkListLit (mkConst ``Nat) (numbers.toList.map mkRawNatLit), hints := .abbrev, safety := .safe }

/-- Some tables with the same numbers as some lists. -/
structure Group where
  tables : Nat := 1
  lists : Nat := 0

/-- Which lists stand in which tables: each table begins with a list, or goes on with the one before. -/
def groupsOf (tables lists : Array Nat) : MetaM (Array Group) := do
  let mut groups := #[]
  let mut t := 0
  let mut l := 0
  while t < tables.size do
    let mut g : Group := { tables := 1, lists := 0 }
    let mut many := tables[t]!
    let mut need := 0
    while l + g.lists < lists.size && need + lists[l + g.lists]! ≤ many do
      need := need + lists[l + g.lists]!; g := { g with lists := g.lists + 1 }
    if g.lists = 0 then
      need := lists[l]!; g := { g with lists := 1 }
      while many < need do
        many := many + (tables[t + g.tables]?.getD 0); g := { g with tables := g.tables + 1 }
        if t + g.tables > tables.size then throwError "the tables end before the program"
    if many ≠ need then throwError "a table ends inside a list"
    groups := groups.push g; t := t + g.tables; l := l + g.lists
  if l ≠ lists.size then throwError "the tables end before the program"
  return groups

/-- Compares the tables of a method with these lists, group by group. The kernel does the comparing. Gives `same_…` and `short_…` about the list `tables_…`, and `lists_…` with all lists. -/
def compareTables (method : String) (lists : Array Name) : MetaM Unit := do
  let tables ← tablesOf method
  let groups ← groupsOf (← tables.mapM fun t => return (← numbersOf t).size) (← lists.mapM fun l => do
    let some v := (← getConstInfo l).value? | throwError "no value"
    return (← listOf v).length)
  let mut t := 0
  let mut f := 0
  let mut parts : List (List Expr × List Expr × Expr) := []
  let mut sizes : List (Expr × Nat × Expr) := []
  for g in groups do
    let ts := ((tables.extract t (t + g.tables)).map (mkConst ·)).toList
    let fs := ((lists.extract f (f + g.lists)).map (mkConst ·)).toList
    let mut proof ← mkEqRefl (← mkAppM ``allNats #[← mkListLit tableType []])
    for c in ts.reverse do
      let some v := (← getConstInfo c.constName!).value? | throwError "no value"
      let (l, p) ← natsProof v
      let is := c.constName!.str "numbers"
      addChecked <| .thmDecl { name := is, levelParams := [], type := ← mkEq (← mkAppM ``natsOf #[c]) l, value := p }
      let (n, q) ← sizeProof v
      let size := c.constName!.str "size"
      addChecked <| .thmDecl { name := size, levelParams := [], type := ← mkEq (← mkAppM ``Array.size #[c]) (mkRawNatLit n), value := q }
      sizes := (c, n, mkConst size) :: sizes
      proof ← mkAppM ``allNats_cons #[mkConst is, proof]
    let tl ← mkListLit tableType ts
    let fl ← mkListLit nats fs
    let name := nameOf ("compared" ++ method) t
    let right ← mkAppM ``List.flatten #[fl]
    let some (_, _, middle) := (← inferType proof).eq? | throwError "no equation"
    let statement ← mkEq (← mkAppM ``allNats #[tl]) right
    let value := mkApp6 (.const ``Eq.trans [1]) nats (← mkAppM ``allNats #[tl]) middle right proof (mkApp2 (.const ``Eq.refl [1]) nats right)
    addChecked <| .thmDecl { name, levelParams := [], type := statement, value }
    parts := (ts, fs, mkConst name) :: parts
    t := t + g.tables
    f := f + g.lists
  let mut proof := mkConst ``Same.nil
  let mut tl ← mkListLit tableType []
  let mut fl ← mkListLit nats []
  for (ts, fs, p) in parts do
    proof := mkAppN (mkConst ``Same.next) #[← mkListLit tableType ts, tl, ← mkListLit nats fs, fl, p, proof]
    -- Written out as one list, so that the kernel has only the new part to compare.
    tl := ts.foldr (fun t l => mkApp3 (.const ``List.cons [.zero]) tableType t l) tl
    fl := fs.foldr (fun f l => mkApp3 (.const ``List.cons [.zero]) nats f l) fl
  let named (s : String) : Name := .str `Machine (s ++ method)
  addChecked <| .defnDecl { name := named "tables", levelParams := [], type := mkApp (.const ``List [.zero]) tableType, value := tl, hints := .abbrev, safety := .safe }
  addChecked <| .defnDecl { name := named "lists", levelParams := [], type := mkApp (.const ``List [.zero]) nats, value := fl, hints := .abbrev, safety := .safe }
  addChecked <| .thmDecl { name := named "same", levelParams := [], type := mkApp2 (mkConst ``Same) (mkConst (named "tables")) (mkConst (named "lists")), value := proof }
  let mut short := mkConst ``Short.nil
  let mut many ← mkListLit tableType []
  for c in tables.reverse do
    let some (e, n, is) := sizes.find? (·.1.constName! == c) | throwError "no table"
    short := mkAppN (mkConst ``Short.next) #[e, many, mkRawNatLit n, is, mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true), short]
    many := mkApp3 (.const ``List.cons [.zero]) tableType e many
  addChecked <| .thmDecl { name := named "short", levelParams := [], type := mkApp (mkConst ``Short) (mkConst (named "tables")), value := short }
  logInfo m!"{method}: {tables.size} tables have the numbers of {lists.size} lists"

/-! ### The method that puts the tables together -/

theorem ask {α : Type} {c : Prop} [Decidable c] {x y : Outcome α} {claim : α → Prop} (h : c → x.ifReturns claim) (g : ¬c → y.ifReturns claim) : (if c then x else y).ifReturns claim := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem after {α β : Type} {x : Outcome α} {f : α → Outcome β} {claim : β → Prop} {part : α → Prop} (h : x.ifReturns part) (g : ∀ a, part a → (f a).ifReturns claim) : (x.bind f).ifReturns claim := by
  rw [Outcome.bind_ifReturns]; exact Outcome.ifReturns_mono h g

theorem add_is (all table : Array (BitVec 32)) (short : table.size ≤ 1024) : (Compiled.Diesis.Largo.CheckedProgram.Add all table).ifReturns fun a => natsOf a = natsOf all ++ natsOf table := by
  unfold Compiled.Diesis.Largo.CheckedProgram.Add
  refine loop_ifReturns (fun s => s.1.toNat ≤ table.size ∧ natsOf s.2 = natsOf all ++ (natsOf table).take s.1.toNat) (by simp) ?_
  rintro ⟨i, a⟩ ⟨le, is⟩
  simp only at le is
  unfold Compiled.Diesis.Largo.CheckedProgram.Add.loop1
  have size : (BitVec.ofNat 32 table.size).toNat = table.size := by simp; omega
  refine ask (fun more => ?_) (fun done => ?_)
  · refine ask (fun h => ?_) (fun _ => trivial)
    have h : i.toNat < table.size := h
    have next : (i + 1#32).toNat = i.toNat + 1 := by simp; omega
    refine ⟨show (i + 1#32).toNat ≤ table.size by omega, ?_⟩
    show natsOf (a.push _) = _ ++ List.take (i + 1#32).toNat _
    rw [next]
    show natsOf (a.push (table.getD i.toNat 0#32)) = _
    rw [List.take_add_one, ← List.append_assoc, ← is]
    simp [natsOf, Array.getElem?_eq_getElem h, Array.getD_eq_getD_getElem?]
  · have : i.toNat = table.size := by
      rw [BitVec.slt_eq_ult_of_msb_eq (by rw [BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2 * i.toNat < 2 ^ 32 by omega), BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)])] at done
      simp [BitVec.ult] at done; omega
    show natsOf a = _
    rw [is, this, List.take_of_length_le (by simp [natsOf])]

/-- One table after the other. -/
noncomputable def chain : List (Array (BitVec 32)) → Array (BitVec 32) → Outcome (Array (BitVec 32))
  | [], all => .value all
  | t :: ts, all => (Compiled.Diesis.Largo.CheckedProgram.Add all t).bind (chain ts)

theorem chain_is : ∀ (ts : List (Array (BitVec 32))) (_ : Short ts) (all : Array (BitVec 32)), (chain ts all).ifReturns fun a => natsOf a = natsOf all ++ allNats ts
  | [], _, all => by show natsOf all = _; simp [allNats]
  | t :: ts, short, all => by
    refine after (add_is all t (short t (by simp))) fun a h => ?_
    refine Outcome.ifReturns_mono (chain_is ts (fun u there => short u (by simp [there])) a) fun b h' => ?_
    rw [h', h]; simp [allNats]

theorem short_all : ∀ (ts : List (Array (BitVec 32))) (_ : Short ts), (allNats ts).length ≤ ts.length * 1024
  | [], _ => by simp [allNats]
  | t :: ts, short => by
    have := short_all ts fun u there => short u (by simp [there])
    have := short t (by simp)
    simp [allNats, natsOf] at *; omega

/-- Tables that are not too many, put together, have the numbers of the functions that they were compared with. -/
theorem together {ts : List (Array (BitVec 32))} {fs : List (List Nat)} (short : Short ts) (same : Same ts fs) (few : ts.length * 1024 < 2 ^ 31) :
    (chain ts #[]).ifReturns fun numbers => numbers.size < 2 ^ 31 ∧ numbers.toList.map BitVec.toNat = fs.flatten := by
  refine Dotnet.Outcome.ifReturns_mono (chain_is ts short #[]) fun numbers is => ?_
  have is : natsOf numbers = allNats ts := by simpa [natsOf] using is
  refine ⟨?_, is.trans same.eq⟩
  have most := short_all ts short
  rw [← is] at most
  simp [natsOf] at most
  omega

/-- `chained Code` proves `Code = chain tablesCode #[]`: the compiled method takes every table once, in this order. -/
elab "chained " method:ident : command => do
  let m := method.getId.toString
  let folder := `Compiled.Diesis.Largo.CheckedProgram
  let some v := (← getConstInfo (folder ++ Name.mkSimple m)).value? | throwError "no value"
  let parts := (#[folder ++ Name.mkSimple m] ++ v.getUsedConstants.filter (·.getString!.startsWith "AddFrom")).map (mkIdent ·)
  let tables := mkIdent (.str `Machine ("tables" ++ m))
  let name := mkIdent (Name.mkSimple ("chain" ++ m))
  let whole := mkIdent (folder ++ Name.mkSimple m)
  Elab.Command.elabCommand <| ← `(set_option maxRecDepth 100000 in
    theorem $name : $whole = chain $tables #[] := by
      delta $tables
      simp only [$[$parts:ident],*, chain, Outcome.bind_bind, Outcome.bind_value])
end Machine
