/-
Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
SPDX-License-Identifier: Apache-2.0

Small declarations of every kind, as a starting point: the tool changes them and compares verdicts.
Something new in Lean's kernel belongs here first; everything else follows from it.
The order matters: every rule is tried on the first sample it fits before it is tried on the second.
-/
namespace Sample
universe u v

-- Families: nested, mutual, indexed, reflexive, with parameters, without constructors, in Prop.
structure Cover (α : Type u) where content : α
inductive Covered | node (inside : Cover Covered) (number : Nat)
inductive Marked | mk (a : optParam Nat 0) (b : outParam Nat)
inductive Tree | leaf | node (children : List Tree)
inductive Rose (α : Type u) | node (value : α) (children : Option (Rose α))
structure Box (α : Type u) where private mk :: content : α
mutual
inductive Even | zero | next (n : Odd)
inductive Odd | next (n : Even)
end
mutual
inductive IsEven : Nat → Prop | zero : IsEven 0 | next (n : Nat) (h : IsOdd n) : IsEven (Nat.succ n)
inductive IsOdd : Nat → Prop | next (n : Nat) (h : IsEven n) : IsOdd (Nat.succ n)
end
inductive Vector (α : Type u) : Nat → Type u | nil : Vector α 0 | cons (a : α) (n : Nat) (v : Vector α n) : Vector α (Nat.succ n)
inductive Branching (α : Type u) | node (next : α → Branching α)
inductive Nothing : Type u
inductive OwnList (α : Type u) | nil | cons (head : α) (tail : OwnList α)
inductive Both (a b : Prop) : Prop | intro (left : a) (right : b)
inductive Holds (p : Prop) : Prop | yes (h : p) (again : Holds p)
structure Point where (x : Nat) (y : Nat)
structure WithProof (p : Nat → Prop) where (val : Nat) (holds : p val)

-- Definitions of each kind, and equations that hold by one rule each.
opaque hidden : Nat
axiom assumed (p : Prop) : p → p
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
abbrev same (α : Sort u) (a : α) : α := a
def marked (a : optParam Nat 0) : outParam Nat := a
theorem delta : twice Nat.succ 3 = Nat.succ 4 := rfl
theorem dependentLet : (let n := Nat.succ 1; let m := n; Nat.succ m) = 3 := rfl
theorem eta (f : Nat → Nat) : (fun x => f x) = f := rfl
theorem structureEta (p : Point) : Point.mk p.x p.y = p := rfl
theorem unitEta (a b : PUnit.{u + 1}) : a = b := rfl
theorem proofs (p : Prop) (a b : p) : a = b := rfl
theorem projection (a b : Nat) : (Point.mk a b).y = b := rfl
theorem iota (n : Nat) : @Nat.rec (fun _ => Nat) 0 (fun _ r => Nat.succ (Nat.succ r)) (Nat.succ n)
  = Nat.succ (Nat.succ (@Nat.rec (fun _ => Nat) 0 (fun _ r => Nat.succ (Nat.succ r)) n)) := rfl
theorem ruleK (n : Nat) (h : n = n) (a : Nat) : @Eq.rec Nat n (fun _ _ => Nat) a n h = a := rfl
theorem quotient (r : Nat → Nat → Prop) (f : Nat → Nat) (h : ∀ a b, r a b → f a = f b) (a : Nat) :
    Quot.lift f h (Quot.mk r a) = f a := rfl
theorem quotientOf (r : Nat → Nat → Prop) (p : Quot r → Prop) (h : ∀ a, p (Quot.mk r a)) (q : Quot r) : p q :=
  Quot.ind h q
theorem levels (f : Sort (max u v) → Sort u) : f = fun (a : Sort (max v u)) => f a := rfl

-- What the kernel computes by itself. Each statement is false when the function is another one.
-- `nat_lit` is the bare literal, without the instances around it.
theorem add : Nat.add (nat_lit 7) (nat_lit 3) = (nat_lit 10) := rfl
theorem sub : Nat.sub (nat_lit 7) (nat_lit 3) = (nat_lit 4) := rfl
theorem mul : Nat.mul (nat_lit 7) (nat_lit 3) = (nat_lit 21) := rfl
theorem pow : Nat.pow (nat_lit 7) (nat_lit 3) = (nat_lit 343) := rfl
theorem beq : Nat.beq (nat_lit 7) (nat_lit 3) = false := rfl
theorem ble : Nat.ble (nat_lit 7) (nat_lit 3) = false := rfl
theorem div : Nat.div (nat_lit 7) (nat_lit 3) = (nat_lit 2) := rfl
theorem mod : Nat.mod (nat_lit 7) (nat_lit 3) = (nat_lit 1) := rfl
theorem gcd : Nat.gcd (nat_lit 6) (nat_lit 4) = (nat_lit 2) := rfl
theorem log2 : Nat.log2 (nat_lit 9) = (nat_lit 3) := rfl
theorem land : Nat.land (nat_lit 7) (nat_lit 3) = (nat_lit 3) := rfl
theorem lor : Nat.lor (nat_lit 4) (nat_lit 3) = (nat_lit 7) := rfl
theorem xor : Nat.xor (nat_lit 7) (nat_lit 3) = (nat_lit 4) := rfl
theorem shiftLeft : Nat.shiftLeft (nat_lit 7) (nat_lit 3) = (nat_lit 56) := rfl
theorem shiftRight : Nat.shiftRight (nat_lit 56) (nat_lit 3) = (nat_lit 7) := rfl
theorem string : String.ofList [Char.ofNat 97] = "a" := rfl
noncomputable def whenEqual (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.beq a b)
noncomputable def whenLess (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)
theorem caseOfBeq : whenEqual (nat_lit 7) (nat_lit 3) = (nat_lit 7) := rfl
theorem caseOfBle : whenLess (nat_lit 7) (nat_lit 3) = (nat_lit 7) := rfl

-- Other functions of the same types, to stand in for them.
def otherBinary (_ _ : Nat) : Nat := 5
def otherTest (_ _ : Nat) : Bool := true
def otherUnary (_ : Nat) : Nat := 5
def otherChar (_ : Nat) : Char := ⟨98, Or.inl (by decide)⟩
def otherString (_ : List Char) : String := ⟨ByteArray.empty, ⟨[], rfl⟩⟩
end Sample
