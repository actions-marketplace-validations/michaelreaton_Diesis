-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Words

/-!
# The numbers in the assembly

The machine takes its program from tables in its own assembly. They are read from the compiled code like everything else, and here they are compared with the steps of the program, table by table.
-/
open Lean Meta Dotnet
namespace Machine

def natsOf (a : Array (BitVec 32)) : List Nat := a.toList.map BitVec.toNat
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

def tableName (t : Nat) : Name := `Compiled.Diesis.Largo.CheckedProgram ++ Name.mkSimple s!"s_table{threeDigits t}"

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

/-- Compares the tables with the functions, group by group. The kernel does the comparing. -/
def compareTables : MetaM Unit := do
  let add (d : Declaration) : MetaM Unit := do
    match (← getEnv).addDeclCore 0 0 d none with
    | .ok env => setEnv env
    | .error e => throwError (e.toMessageData {})
  let nats := mkApp (.const ``List [.zero]) (mkConst ``Nat)
  let table := mkApp (.const ``Array [.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 32))
  let mut numbers := #[]
  while (← getEnv).contains (Compile.nm "steps" numbers.size) do
    let some v := (← getConstInfo (Compile.nm "steps" numbers.size)).value? | throwError "no value"
    numbers := numbers.push (← numbersOf v)
  let mut t := 0
  let mut f := 0
  let mut parts : List (List Expr × List Expr × Expr) := []
  let mut sizes : List (Expr × Nat × Expr) := []
  for g in group numbers do
    let ts := (List.range g.tables.size).map (mkConst <| tableName <| t + ·)
    let fs := (List.range g.functions).map (mkConst <| Compile.nm "steps" <| f + ·)
    let mut proof ← mkEqRefl (← mkAppM ``allNats #[← mkListLit table []])
    for c in ts.reverse do
      let some v := (← getConstInfo c.constName!).value? | throwError "no value"
      let (l, p) ← natsProof v
      let is := c.constName!.str "numbers"
      add <| .thmDecl { name := is, levelParams := [], type := ← mkEq (← mkAppM ``natsOf #[c]) l, value := p }
      let (n, q) ← sizeProof v
      let size := c.constName!.str "size"
      add <| .thmDecl { name := size, levelParams := [], type := ← mkEq (← mkAppM ``Array.size #[c]) (mkRawNatLit n), value := q }
      sizes := (c, n, mkConst size) :: sizes
      proof ← mkAppM ``allNats_cons #[mkConst is, proof]
    let tl ← mkListLit table ts
    let fl ← mkListLit nats fs
    let name := Compile.nm "table" t
    let right ← mkAppM ``List.flatten #[fl]
    let some (_, _, middle) := (← inferType proof).eq? | throwError "no equation"
    let statement ← mkEq (← mkAppM ``allNats #[tl]) right
    let value := mkApp6 (.const ``Eq.trans [1]) nats (← mkAppM ``allNats #[tl]) middle right proof (mkApp2 (.const ``Eq.refl [1]) nats right)
    add <| .thmDecl { name, levelParams := [], type := statement, value }
    parts := (ts, fs, mkConst name) :: parts
    t := t + g.tables.size
    f := f + g.functions
  if (← getEnv).contains (tableName t) then throwError "there are more tables than the program needs"
  let mut proof := mkConst ``Same.nil
  let mut tl ← mkListLit table []
  let mut fl ← mkListLit nats []
  for (ts, fs, p) in parts do
    proof := mkAppN (mkConst ``Same.next) #[← mkListLit table ts, tl, ← mkListLit nats fs, fl, p, proof]
    -- Written out as one list, so that the kernel has only the new part to compare.
    tl := ts.foldr (fun t l => mkApp3 (.const ``List.cons [.zero]) table t l) tl
    fl := fs.foldr (fun f l => mkApp3 (.const ``List.cons [.zero]) nats f l) fl
  let tables := mkConst `Machine.tables
  add <| .defnDecl { name := `Machine.tables, levelParams := [], type := mkApp (.const ``List [.zero]) table, value := ← mkListLit table ((List.range t).map (mkConst <| tableName ·)), hints := .abbrev, safety := .safe }
  add <| .thmDecl { name := `Machine.tables_same, levelParams := [], type := mkApp2 (mkConst ``Same) tables (mkConst `Machine.functionSteps), value := proof }
  let mut short := mkConst ``Short.nil
  let mut many ← mkListLit table []
  -- The tables of a group were taken from the last to the first.
  for c in ((List.range t).map tableName).reverse do
    let some (e, n, is) := sizes.find? (·.1.constName! == c) | throwError "no table"
    short := mkAppN (mkConst ``Short.next) #[e, many, mkRawNatLit n, is, mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true), short]
    many := mkApp3 (.const ``List.cons [.zero]) table e many
  add <| .thmDecl { name := `Machine.tables_short, levelParams := [], type := mkApp (mkConst ``Short) tables, value := short }
  logInfo m!"{t} tables have the numbers of {f} functions"

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval compareTables

/-! ### The method that puts the tables together -/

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

set_option maxRecDepth 100000 in
/-- The compiled method takes every table once, in this order. -/
theorem numbers_chain : Compiled.Diesis.Largo.CheckedProgram.Numbers = chain tables #[] := by
  delta tables
  simp only [Compiled.Diesis.Largo.CheckedProgram.Numbers, Compiled.Diesis.Largo.CheckedProgram.AddFrom000, Compiled.Diesis.Largo.CheckedProgram.AddFrom016, Compiled.Diesis.Largo.CheckedProgram.AddFrom032, Compiled.Diesis.Largo.CheckedProgram.AddFrom048, Compiled.Diesis.Largo.CheckedProgram.AddFrom064, Compiled.Diesis.Largo.CheckedProgram.AddFrom080, Compiled.Diesis.Largo.CheckedProgram.AddFrom096, Compiled.Diesis.Largo.CheckedProgram.AddFrom112, Compiled.Diesis.Largo.CheckedProgram.AddFrom128, Compiled.Diesis.Largo.CheckedProgram.AddFrom144, Compiled.Diesis.Largo.CheckedProgram.AddFrom160, Compiled.Diesis.Largo.CheckedProgram.AddFrom176, Compiled.Diesis.Largo.CheckedProgram.AddFrom192, Compiled.Diesis.Largo.CheckedProgram.AddFrom208, Compiled.Diesis.Largo.CheckedProgram.AddFrom224, Compiled.Diesis.Largo.CheckedProgram.AddFrom240, Compiled.Diesis.Largo.CheckedProgram.AddFrom256, Compiled.Diesis.Largo.CheckedProgram.AddFrom272, Compiled.Diesis.Largo.CheckedProgram.AddFrom288, Compiled.Diesis.Largo.CheckedProgram.AddFrom304, Compiled.Diesis.Largo.CheckedProgram.AddFrom320, Outcome.bind_bind, chain, Outcome.bind_value]
end Machine
