-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Gives

/-!
# The numbers that one loop runs, and why running them gives what the program gives

`Rest C K D q l w`: going on at the place `q` of the numbers `C` with the values `l` in the frame ends with the value `w`, if `D` says what the functions give that are called.
`expr` and `into` read numbers and compare them with a program. What they accept runs like it: `function_ok`.
-/
namespace Machine

/-- With these values for its locals, the function `f` of the program gives `v`. -/
def Does (P : List Code) (f : Nat) (vs : List Val) (v : Val) : Prop := ∃ b, P[f]? = some b ∧ Gives P (.con 0 vs) b v

/-- What a place says: a value of the frame, or from 2^31 on one of the constants, counted from the end. -/
def Opd (K : List Val) (l : List Val) (x : Nat) (v : Val) : Prop := if x < 2 ^ 31 then l[x]? = some v else K[2 ^ 32 - 1 - x]? = some v

inductive Opds (C : Nat → Option Nat) (K l : List Val) : Nat → Nat → List Val → Prop
  | nil {q} : Opds C K l q 0 []
  | cons {q n x v vs} : C q = some x → Opd K l x v → Opds C K l (q + 1) n vs → Opds C K l q (n + 1) (v :: vs)

inductive Rest (C : Nat → Option Nat) (K : List Val) (D : Nat → List Val → Val → Prop) : Nat → List Val → Val → Prop
  | make {q l t n vs w} : C q = some 0 → C (q + 1) = some t → C (q + 2) = some n → Opds C K l (q + 3) n vs → Rest C K D (q + 3 + n) (l ++ [.con t vs]) w → Rest C K D q l w
  | call {q l f n vs v w} : C q = some 1 → C (q + 1) = some f → C (q + 2) = some n → Opds C K l (q + 3) n vs → D f vs v → Rest C K D (q + 3 + n) (l ++ [v]) w → Rest C K D q l w
  | last {q l f n vs w} : C q = some 2 → C (q + 1) = some f → C (q + 2) = some n → Opds C K l (q + 3) n vs → D f vs w → Rest C K D q l w
  | ret {q l x w} : C q = some 3 → C (q + 1) = some x → Opd K l x w → Rest C K D q l w
  | choose {q l x n t vs to w} : C q = some 4 → C (q + 1) = some x → C (q + 2) = some n → Opd K l x (.con t vs) → t < n → C (q + 3 + 2 * t) = some to → C (q + 4 + 2 * t) = some vs.length →
      Rest C K D to (l ++ vs) w → Rest C K D q l w
  | zero {q l x w} : C q = some 6 → C (q + 1) = some x → Opd K l x (.num 0) → Rest C K D (q + 3) l w → Rest C K D q l w
  | more {q l x v to w} : C q = some 6 → C (q + 1) = some x → C (q + 2) = some to → Opd K l x v → v ≠ .num 0 → Rest C K D to l w → Rest C K D q l w
  | before {q l x m w} : C q = some 7 → C (q + 1) = some x → Opd K l x (.num (m + 1)) → Rest C K D (q + 2) (l ++ [.num m]) w → Rest C K D q l w
  | prim {q l o n vs p v w} : C q = some 8 → C (q + 1) = some o → C (q + 2) = some n → Opds C K l (q + 3) n vs → primAt o = some p → p.Gives vs v → Rest C K D (q + 3 + n) (l ++ [v]) w → Rest C K D q l w
  | join {q l h x v to w} : C q = some 9 → C (q + 1) = some h → C (q + 2) = some x → C (q + 3) = some to → Opd K l x v → Rest C K D to (l.take h ++ [v]) w → Rest C K D q l w
  | same {q l x y a b t to w} : C q = some 10 → C (q + 1) = some x → C (q + 2) = some y → C (q + 3) = some to → Opd K l x a → Opd K l y b →
      Prim.Gives .eq [a, b] (.bool t) → Rest C K D (if t then q + 4 else to) l w → Rest C K D q l w
  | less {q l x y a b t to w} : C q = some 11 → C (q + 1) = some x → C (q + 2) = some y → C (q + 3) = some to → Opd K l x a → Opd K l y b →
      Prim.Gives .lt [a, b] (.bool t) → Rest C K D (if t then q + 4 else to) l w → Rest C K D q l w

/-! ### Comparing numbers with a program -/

/-- Where a value is: at a place of the frame, or known from the program. -/
inductive Spot where
  | place (x : Nat)
  | is (v : Val)

mutual
def Val.same : Val → Val → Bool
  | .num a, .num b => Nat.beq a b
  | .con t as, .con s bs => Nat.beq t s && Val.sames as bs
  | _, _ => false
def Val.sames : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Val.sames as bs
  | _, _ => false
end

def word (a : Nat) (ws : List Nat) : Option (List Nat) := match ws with | x :: r => if Nat.beq x a then some r else none | [] => none

def spot (K : List Val) (s : Spot) (ws : List Nat) : Option (List Nat) :=
  match ws, s with
  | x :: r, .place y => if Nat.beq x y && Nat.blt x (2 ^ 31) then some r else none
  | x :: r, .is v => match K[2 ^ 32 - 1 - x]? with | some u => if Nat.ble (2 ^ 31) x && u.same v then some r else none | none => none
  | [], _ => none

def spots (K : List Val) : List Spot → List Nat → Option (List Nat)
  | [], ws => some ws
  | s :: ss, ws => (spot K s ws).bind (spots K ss)

/-- The targets and numbers of branches in a table. -/
def table : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, ws => some ([], ws)
  | n + 1, to :: k :: ws => (table n ws).map fun r => ((to, k) :: r.1, r.2)
  | _ + 1, _ => none

/-- What follows a part: its value is that of the function, or goes to the place `h` of the frame, and it goes on at `to`. -/
abbrev End := Option (Nat × Nat)

def finish (K : List Val) (e : End) (s : Spot) (ws : List Nat) : Option (Nat × List Nat) :=
  match e with
  | none => ((word 3 ws).bind (spot K s)).map (2, ·)
  | some (h, to) => ((((word 9 ws).bind (word h)).bind (spot K s)).bind (word to)).map (4, ·)

def Prim.number : Prim → Nat
  | .eq => 0 | .add => 1 | .sub => 2 | .mul => 3 | .div => 4 | .mod => 5 | .lt => 6 | .le => 7 | .max => 8 | .min => 9 | .pow => 10 | .gcd => 11 | .land => 12 | .lor => 13 | .xor => 14 | .shl => 15 | .shr => 16
  | .log => 17 | .tag => 18 | .part => 19 | .asNumber => 20 | .find => 21 | .loose => 22 | .free => 23 | .param => 24
theorem Prim.number_ok (p : Prim) : primAt p.number = some p := by cases p <;> rfl

/-- The operation of a test with two ways. -/
def testOf : Code → List Code → Option (Nat × Code × Code × Code × Code)
  | .prim .eq [a, b], [no, yes] => some (10, a, b, no, yes)
  | .prim .lt [a, b], [no, yes] => some (11, a, b, no, yes)
  | _, _ => none

def newSpots (top : Nat) : Nat → List Spot
  | 0 => []
  | k + 1 => .place top :: newSpots (top + 1) k

/-- What has been read: how many places the frame has now, the next place of the numbers, the numbers from there on, and the hints that are left. -/
structure At' where
  top : Nat
  q : Nat
  ws : List Nat
  hints : List Nat

/-- An instruction with a list of values that puts one value on the frame. -/
def made (K : List Val) (op a : Nat) (ss : List Spot) (s : At') : Option (Spot × At') :=
  ((((word op s.ws).bind (word a)).bind (word ss.length)).bind (spots K ss)).map fun ws => (.place s.top, ⟨s.top + 1, s.q + 3 + ss.length, ws, s.hints⟩)

mutual
/-- After these numbers the value of `c` is at the spot. -/
def expr (K : List Val) : Nat → List Spot → Code → At' → Option (Spot × At')
  | 0, _, _, _ => none
  | n + 1, env, .var i, s => (env[i]?).map (·, s)
  | n + 1, env, .quote v, s => some (.is v, s)
  | n + 1, env, .con t cs, s => (exprs K n env cs s).bind fun r => made K 0 t r.1 r.2
  | n + 1, env, .call f cs, s => (exprs K n env cs s).bind fun r => made K 1 f r.1 r.2
  | n + 1, env, .prim p cs, s => (exprs K n env cs s).bind fun r => made K 8 p.number r.1 r.2
  | n + 1, env, .lete c b, s => (expr K n env c s).bind fun r => expr K n (r.1 :: env) b r.2
  | n + 1, _, .stuck, s => (word 13 s.ws).map fun ws => (.place s.top, ⟨s.top + 1, s.q + 1, ws, s.hints⟩)
  | n + 1, env, c, s =>
    match s.hints with
    | to :: hints => (into K n (some (s.top, to)) env c { s with hints }).bind fun r => if Nat.beq r.q to then some (.place s.top, { r with top := s.top + 1 }) else none
    | [] => none
/-- After these numbers the values of `cs` are at the spots. -/
def exprs (K : List Val) : Nat → List Spot → List Code → At' → Option (List Spot × At')
  | 0, _, _, _ => none
  | _ + 1, _, [], s => some ([], s)
  | n + 1, env, c :: cs, s => (expr K n env c s).bind fun r => (exprs K n env cs r.2).map fun k => (r.1 :: k.1, k.2)
/-- These numbers end with the value of `c`. -/
def into (K : List Val) : Nat → End → List Spot → Code → At' → Option At'
  | 0, _, _, _, _ => none
  | n + 1, e, env, .lete c b, s => (expr K n env c s).bind fun r => into K n e (r.1 :: env) b r.2
  | n + 1, _, _, .stuck, s => (word 13 s.ws).map fun ws => { s with q := s.q + 1, ws }
  | n + 1, e, env, .natCase c z d, s => (expr K n env c s).bind fun r => ((word 6 r.2.ws).bind (spot K r.1)).bind fun ws =>
      match ws with
      | [] => none
      | to :: ws => (into K n e env z { r.2 with q := r.2.q + 3, ws }).bind fun u => if Nat.beq u.q to then
          ((word 7 u.ws).bind (spot K r.1)).bind fun ws => into K n e (.place r.2.top :: env) d { u with top := r.2.top + 1, q := u.q + 2, ws } else none
  | n + 1, e, env, .case c cs, s =>
      match testOf c cs with
      | some (o, a, b, no, yes) => (exprs K n env [a, b] s).bind fun r => ((word o r.2.ws).bind (spots K r.1)).bind fun ws =>
          match ws with
          | [] => none
          | to :: ws => (into K n e env yes { r.2 with q := r.2.q + 4, ws }).bind fun u => if Nat.beq u.q to then into K n e env no { u with top := r.2.top } else none
      | none => (expr K n env c s).bind fun r => (((word 4 r.2.ws).bind (spot K r.1)).bind (word cs.length)).bind fun ws => (table cs.length ws).bind fun t =>
          alts K n e env cs t.1 { r.2 with q := r.2.q + 3 + 2 * cs.length, ws := t.2 }
  | n + 1, none, env, .call f cs, s => (exprs K n env cs s).bind fun r =>
      match (((word 2 r.2.ws).bind (word f)).bind (word r.1.length)).bind (spots K r.1) with
      | some ws => some { r.2 with q := r.2.q + 3 + r.1.length, ws }
      | none => (made K 1 f r.1 r.2).bind fun u => (finish K none u.1 u.2.ws).map fun w => { u.2 with q := u.2.q + w.1, ws := w.2 }
  | n + 1, e, env, c, s => (expr K n env c s).bind fun u => (finish K e u.1 u.2.ws).map fun w => { u.2 with q := u.2.q + w.1, ws := w.2 }
/-- The ways of a choice, one after the other. A target zero is a way that is never taken. -/
def alts (K : List Val) : Nat → End → List Spot → List Code → List (Nat × Nat) → At' → Option At'
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, [], [], s => some s
  | n + 1, e, env, c :: cs, (to, k) :: ts, s =>
      if Nat.beq to 0 then alts K n e env cs ts s
      else if Nat.beq to s.q then (into K n e (newSpots s.top k ++ env) c { s with top := s.top + k }).bind fun u => alts K n e env cs ts { u with top := s.top }
      else none
  | _ + 1, _, _, _, _, _ => none
end

/-- The numbers of one function, from the place `q` on, for `k` values. -/
def function (K : List Val) (k q : Nat) (c : Code) (ws hints : List Nat) : Bool :=
  match into K (ws.length * 4 + 100) none (newSpots 0 k) c ⟨k, q, ws, hints⟩ with
  | some r => r.ws.isEmpty && r.hints.isEmpty
  | none => false
end Machine
