-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

/-!
# A small language for programs on trees

`Val` are trees, `Code` is a program without functions as values, `Ev` says what a program gives.  A program that gives
nothing (no branch, wrong use of an operation, no end) has no `Ev`: every statement here is about what it gives if it does.
-/
namespace Machine

inductive Val where
  | con (tag : Nat) (args : List Val)
  | num (n : Nat)
  deriving Repr, Inhabited

end Machine

namespace Loop
open Machine (Val)

/-!
### What is known of a value

The machine keeps a second cell beside each tree: 16 bits for loose variables, 13 for free ones, and 3 for the parameters of levels. The program can ask for them. `Cutoffs.lean` says what they mean for terms.
-/

def larger (a b : BitVec 32) : BitVec 32 := if a.ult b then b else a
def both (a b : BitVec 32) : BitVec 32 := (larger (a &&& 65535#32) (b &&& 65535#32) ||| larger (a &&& 536805376#32) (b &&& 536805376#32)) ||| ((a ||| b) &&& 2684354560#32)
def under (a : BitVec 32) : BitVec 32 := if decide (a &&& 65535#32 = 0#32) || decide (a &&& 65535#32 = 65535#32) then a else a - 1#32
/-- One more than the number, or the limit. -/
def next (limit : Nat) : Val → BitVec 32
  | .num n => if n < limit then BitVec.ofNat 32 (n + 1) else BitVec.ofNat 32 limit
  | .con _ _ => BitVec.ofNat 32 limit

def known1 (tag : BitVec 32) (a : Val) (k : BitVec 32) : BitVec 32 :=
  if tag = 0#32 then next 65535 a
  else if tag = 1#32 then k &&& 536870912#32
  else if tag = 4#32 then 536870912#32
  else if tag = 2#32 then if k &&& 536870912#32 = 0#32 then 0#32 else 2147483648#32
  else 0#32
def known2 (tag : BitVec 32) (a : Val) (k l : BitVec 32) : BitVec 32 :=
  if tag = 4#32 then both k l &&& 3758096383#32
  else if decide (tag = 5#32) || decide (tag = 6#32) then both k (under l) &&& 3758096383#32
  else if tag = 1#32 then ((next 8191 a <<< 16#32) ||| (l &&& 2147483648#32)) ||| (if decide (k &&& 536870912#32 = 0#32) && decide (l &&& 1073741824#32 = 0#32) then 0#32 else 1073741824#32)
  else if tag = 2#32 then (k ||| l) &&& 536870912#32
  else if tag = 3#32 then ((k ||| l) &&& 536870912#32) ||| (if decide (l &&& 1073741824#32 = 0#32) then 0#32 else 2147483648#32)
  else 0#32
def known3 (tag : BitVec 32) (k l m : BitVec 32) : BitVec 32 :=
  if tag = 7#32 then both (both k l) (under m) &&& 3758096383#32
  else if tag = 9#32 then m &&& 2684354559#32
  else 0#32

def known : Val → BitVec 32
  | .con t [a] => known1 (BitVec.ofNat 32 t) a (known a)
  | .con t [a, b] => known2 (BitVec.ofNat 32 t) a (known a) (known b)
  | .con t [a, b, c] => known3 (BitVec.ofNat 32 t) (known a) (known b) (known c)
  | _ => 0#32

end Loop

namespace Machine

inductive Prim where
  | eq | add | sub | mul | div | mod | lt | le | max | min | pow | gcd | land | lor | xor | shl | shr | log | tag | part | asNumber | find | loose | free | param
  deriving Repr, DecidableEq, Inhabited

inductive Code where
  | var (i : Nat)
  | quote (v : Val)
  | con (tag : Nat) (args : List Code)
  | case (c : Code) (alts : List Code)
  | natCase (c z s : Code)
  | lete (c b : Code)
  | call (f : Nat) (args : List Code)
  | prim (p : Prim) (args : List Code)
  | ask (k : Nat) (args : List Code)
  | stuck
  deriving Repr, Inhabited

/-- The number of the constructor plus one, and zero for a number. -/
def Val.tag : Val → Nat
  | .con t _ => t + 1
  | .num _ => 0
def Val.args : Val → List Val
  | .con _ vs => vs
  | .num _ => []
def Val.part (v : Val) (i : Nat) : Val := v.args.getD i (.num 0)
def Val.asNumber : Val → Nat
  | .con _ _ => 0
  | .num n => n
/-- A bound for the loose variables of a term, one for its free variables, and whether it has a parameter of a level. The limit says that the bound is not known. -/
def Val.loose (v : Val) : Nat := (Loop.known v &&& 65535#32).toNat
def Val.free (v : Val) : Nat := ((Loop.known v >>> 16#32) &&& 8191#32).toNat
def Val.param (v : Val) : Nat := if (Loop.known v).slt 0#32 then 1 else 0
def Val.bool (b : Bool) : Val := .con (if b then 1 else 0) []

/-- The first part of the first part: where the name of a constant stands in the tree of the constant. -/
def Val.key (v : Val) : Val := (v.part 0).part 0
/-- Looking for the first element with this key in the tree of a list gives this. -/
inductive FindIn (k : Val) : Val → Val → Prop
  | none : FindIn k (.con 0 []) (.con 0 [])
  | here (x r) : x.key = k → FindIn k (.con 1 [x, r]) (.con 1 [x])
  | next (x r w) : x.key ≠ k → FindIn k r w → FindIn k (.con 1 [x, r]) w

/-- What an operation gives. `eq` is a relation, since trees are compared as a whole. -/
inductive Prim.Gives : Prim → List Val → Val → Prop
  | same (a) : Gives .eq [a, a] (.bool true)
  | other (a b) : a ≠ b → Gives .eq [a, b] (.bool false)
  | add (a b) : Gives .add [.num a, .num b] (.num (a + b))
  | sub (a b) : Gives .sub [.num a, .num b] (.num (a - b))
  | mul (a b) : Gives .mul [.num a, .num b] (.num (a * b))
  | div (a b) : Gives .div [.num a, .num b] (.num (a / b))
  | mod (a b) : Gives .mod [.num a, .num b] (.num (a % b))
  | lt (a b) : Gives .lt [.num a, .num b] (.bool (decide (a < b)))
  | le (a b) : Gives .le [.num a, .num b] (.bool (decide (a ≤ b)))
  | max (a b) : Gives .max [.num a, .num b] (.num (Nat.max a b))
  | min (a b) : Gives .min [.num a, .num b] (.num (Nat.min a b))
  | pow (a b) : Gives .pow [.num a, .num b] (.num (a ^ b))
  | gcd (a b) : Gives .gcd [.num a, .num b] (.num (Nat.gcd a b))
  | land (a b) : Gives .land [.num a, .num b] (.num (Nat.land a b))
  | lor (a b) : Gives .lor [.num a, .num b] (.num (Nat.lor a b))
  | xor (a b) : Gives .xor [.num a, .num b] (.num (Nat.xor a b))
  | shl (a b) : Gives .shl [.num a, .num b] (.num (Nat.shiftLeft a b))
  | shr (a b) : Gives .shr [.num a, .num b] (.num (Nat.shiftRight a b))
  | log (a) : Gives .log [.num a] (.num (Nat.log2 a))
  | tag (v) : Gives .tag [v] (.num v.tag)
  | part (v i) : i < v.args.length → Gives .part [v, .num i] (v.part i)
  | asNumber (n) : Gives .asNumber [.num n] (.num n)
  | find (l k w) : FindIn k l w → Gives .find [l, k] w
  | loose (v) : Gives .loose [v] (.num v.loose)
  | free (v) : Gives .free [v] (.num v.free)
  | param (v) : Gives .param [v] (.num v.param)

/-- What questions to somebody else are answered with. -/
abbrev Oracle := Nat → List Val → Val → Prop

mutual
inductive Ev (T : Nat → Option Code) (O : Oracle) : Nat → List Val → Code → Val → Prop
  | var {n ρ i v} : ρ[i]? = some v → Ev T O n ρ (.var i) v
  | quote {n ρ v} : Ev T O n ρ (.quote v) v
  | con {n ρ t cs vs} : EvL T O n ρ cs vs → Ev T O n ρ (.con t cs) (.con t vs)
  | case {n ρ c alts t vs b v} : Ev T O n ρ c (.con t vs) → alts[t]? = some b → Ev T O n (vs ++ ρ) b v →
      Ev T O n ρ (.case c alts) v
  | zero {n ρ c z s v} : Ev T O n ρ c (.num 0) → Ev T O n ρ z v → Ev T O n ρ (.natCase c z s) v
  | succ {n ρ c z s m v} : Ev T O n ρ c (.num (m + 1)) → Ev T O n (.num m :: ρ) s v → Ev T O n ρ (.natCase c z s) v
  | lete {n ρ c b v w} : Ev T O n ρ c v → Ev T O n (v :: ρ) b w → Ev T O n ρ (.lete c b) w
  | call {n ρ f cs vs b v} : EvL T O (n + 1) ρ cs vs → T f = some b → Ev T O n vs b v → Ev T O (n + 1) ρ (.call f cs) v
  | prim {n ρ p cs vs v} : EvL T O n ρ cs vs → p.Gives vs v → Ev T O n ρ (.prim p cs) v
  | ask {n ρ k cs vs v} : EvL T O n ρ cs vs → O k vs v → Ev T O n ρ (.ask k cs) v
inductive EvL (T : Nat → Option Code) (O : Oracle) : Nat → List Val → List Code → List Val → Prop
  | nil {n ρ} : EvL T O n ρ [] []
  | cons {n ρ c cs v vs} : Ev T O n ρ c v → EvL T O n ρ cs vs → EvL T O n ρ (c :: cs) (v :: vs)
end

/-- If the program gives anything, then `v`. -/
def Den (T : Nat → Option Code) (O : Oracle) (n : Nat) (ρ : List Val) (c : Code) (v : Val) : Prop :=
  ∀ w, Ev T O n ρ c w → w = v
def DenL (T : Nat → Option Code) (O : Oracle) (n : Nat) (ρ : List Val) (c : List Code) (v : List Val) : Prop :=
  ∀ w, EvL T O n ρ c w → w = v

/-- Values of a type as trees. -/
class Enc (α : Type u) where
  enc : α → Val
export Enc (enc)
class EncInj (α : Type u) [Enc α] : Prop where
  inj : ∀ {a b : α}, enc a = enc b → a = b

namespace Den
variable {T : Nat → Option Code} {O : Oracle} {n : Nat} {ρ : List Val}

theorem var {i : Nat} {v : Val} (h : ρ[i]? = some v) : Den T O n ρ (.var i) v := by
  intro w e; cases e with | var h' => rw [h] at h'; exact (Option.some.inj h').symm
theorem quote {v : Val} : Den T O n ρ (.quote v) v := by intro w e; cases e; rfl
theorem nil : DenL T O n ρ [] [] := by intro w e; cases e; rfl
theorem cons {c cs v vs} (h : Den T O n ρ c v) (hs : DenL T O n ρ cs vs) : DenL T O n ρ (c :: cs) (v :: vs) := by
  intro w e; cases e with | cons a b => rw [h _ a, hs _ b]
theorem con {t cs vs} (h : DenL T O n ρ cs vs) : Den T O n ρ (.con t cs) (.con t vs) := by
  intro w e; cases e with | con a => rw [h _ a]
theorem case {c alts t vs b v} (h : Den T O n ρ c (.con t vs)) (hb : alts[t]? = some b)
    (hv : Den T O n (vs ++ ρ) b v) : Den T O n ρ (.case c alts) v := by
  intro w e
  cases e with
  | case a x y => cases h _ a; rw [hb] at x; cases x; exact hv _ y
theorem zero {c z s v} (h : Den T O n ρ c (.num 0)) (hv : Den T O n ρ z v) : Den T O n ρ (.natCase c z s) v := by
  intro w e
  cases e with
  | zero _ x => exact hv _ x
  | succ x _ => cases h _ x
theorem succ {c z s m v} (h : Den T O n ρ c (.num (m + 1))) (hv : Den T O n (.num m :: ρ) s v) :
    Den T O n ρ (.natCase c z s) v := by
  intro w e
  cases e with
  | zero x _ => cases h _ x
  | succ x y => cases h _ x; exact hv _ y
theorem lete {c b v w} (h : Den T O n ρ c v) (hv : Den T O n (v :: ρ) b w) : Den T O n ρ (.lete c b) w := by
  intro x e; cases e with | lete a y => cases h _ a; exact hv _ y
theorem call {f cs vs b v} (hs : DenL T O n ρ cs vs) (hb : T f = some b)
    (hv : ∀ m, m < n → Den T O m vs b v) : Den T O n ρ (.call f cs) v := by
  intro x e
  cases e with
  | call a y z => cases hs _ a; rw [hb] at y; cases y; exact hv _ (Nat.lt_succ_self _) _ z
theorem prim2 {p : Prim} {a b x y v} (hx : Den T O n ρ a x) (hy : Den T O n ρ b y)
    (hv : ∀ w, p.Gives [x, y] w → w = v) : Den T O n ρ (.prim p [a, b]) v := by
  intro w e
  cases e with
  | prim s g => cases cons hx (cons hy nil) _ s; exact hv _ g
theorem prim1 {p : Prim} {a x v} (hx : Den T O n ρ a x) (hv : ∀ w, p.Gives [x] w → w = v) : Den T O n ρ (.prim p [a]) v := by
  intro w e
  cases e with
  | prim s g => cases cons hx nil _ s; exact hv _ g
theorem ask {k cs vs v} (hs : DenL T O n ρ cs vs) (hv : ∀ w, O k vs w → w = v) : Den T O n ρ (.ask k cs) v := by
  intro w e; cases e with | ask s g => cases hs _ s; exact hv _ g
theorem stuck {v} : Den T O n ρ .stuck v := by intro w e; cases e
theorem cast {c v w} (h : Den T O n ρ c v) (e : v = w) : Den T O n ρ c w := e ▸ h
end Den

theorem enc_inj [Enc α] [EncInj α] {a b : α} : enc a = enc b ↔ a = b := ⟨EncInj.inj, fun h => h ▸ rfl⟩

/-- A tree as it is. -/
instance : Enc Val := ⟨id⟩
instance : EncInj Val := ⟨id⟩
instance : Enc Bool := ⟨Val.bool⟩
instance : Enc Nat := ⟨.num⟩
def encList (f : α → Val) : List α → Val
  | [] => .con 0 []
  | a :: as => .con 1 [f a, encList f as]
instance : Enc (Fin n) := ⟨fun a => .con 0 [enc a.val]⟩
instance : Enc (BitVec n) := ⟨fun a => .con 0 [enc a.toFin]⟩
instance : Enc UInt8 := ⟨fun a => .con 0 [enc a.toBitVec]⟩
instance : Enc UInt32 := ⟨fun a => .con 0 [enc a.toBitVec]⟩
instance : Enc Char := ⟨fun a => .con 0 [enc a.val]⟩
instance [Enc α] : Enc (List α) := ⟨encList enc⟩
instance [Enc α] : Enc (Array α) := ⟨fun a => .con 0 [enc a.toList]⟩
instance [Enc α] : Enc (Option α) := ⟨fun | none => .con 0 [] | some a => .con 1 [enc a]⟩
instance [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => .con 0 [enc p.1, enc p.2]⟩
instance [Enc α] [Enc β] : Enc (Sum α β) := ⟨fun | .inl a => .con 0 [enc a] | .inr a => .con 1 [enc a]⟩
instance [Enc ε] [Enc α] : Enc (Except ε α) := ⟨fun | .error e => .con 0 [enc e] | .ok a => .con 1 [enc a]⟩
instance [i : Enc α] : Enc (Id α) := ⟨i.enc⟩
instance [Enc α] : Enc (ForInStep α) := ⟨fun | .done a => .con 0 [enc a] | .yield a => .con 1 [enc a]⟩
instance : Enc Unit := ⟨fun _ => .con 0 []⟩
instance : Enc PUnit := ⟨fun _ => .con 0 []⟩
instance : Enc String := ⟨fun s => enc s.toList⟩
instance : Enc ByteArray := ⟨fun s => .con 0 [enc s.data]⟩

instance : EncInj Bool := ⟨by intro a b h; cases a <;> cases b <;> simp_all [enc, Val.bool]⟩
instance : EncInj Nat := ⟨by intro a b h; exact Val.num.inj h⟩
instance : EncInj (Fin n) := ⟨by intro a b h; simp only [enc, Val.con.injEq, List.cons.injEq, and_true, true_and, Val.num.injEq] at h; exact Fin.ext h⟩
theorem one_inj {t : Nat} {a b : Val} (h : Val.con t [a] = Val.con t [b]) : a = b := by injection h with _ h; injection h
instance : EncInj (BitVec n) := ⟨fun h => BitVec.toFin_inj.mp (EncInj.inj (one_inj h))⟩
instance : EncInj UInt8 := ⟨fun h => UInt8.toBitVec_inj.mp (EncInj.inj (one_inj h))⟩
instance : EncInj UInt32 := ⟨fun h => UInt32.toBitVec_inj.mp (EncInj.inj (one_inj h))⟩
instance : EncInj Char := ⟨fun h => Char.ext (EncInj.inj (one_inj h))⟩
instance [Enc α] [EncInj α] : EncInj (List α) := ⟨by
  intro a
  induction a with
  | nil => intro b h; cases b with | nil => rfl | cons => simp [enc, encList] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [enc, encList] at h
    | cons y ys =>
      simp only [enc, encList, Val.con.injEq, List.cons.injEq, and_true, true_and] at h
      rw [EncInj.inj h.1, ih h.2]⟩
instance [Enc α] [EncInj α] : EncInj (Array α) := ⟨by
  intro a b h; simp only [enc, Val.con.injEq, List.cons.injEq, and_true, true_and] at h
  exact Array.ext' (EncInj.inj h)⟩
instance [Enc α] [EncInj α] : EncInj (Option α) := ⟨by
  intro a b h; cases a <;> cases b <;> simp [enc] at h
  · rfl
  · rw [EncInj.inj h]⟩
instance [Enc α] [EncInj α] [Enc β] [EncInj β] : EncInj (α × β) := ⟨by
  intro ⟨a, b⟩ ⟨c, d⟩ h; simp only [enc, Val.con.injEq, List.cons.injEq, and_true, true_and] at h
  rw [EncInj.inj h.1, EncInj.inj h.2]⟩
instance : EncInj Unit := ⟨by intro a b _; rfl⟩
instance : EncInj String := ⟨by intro a b h; exact String.toList_inj.mp (EncInj.inj h)⟩
instance : EncInj ByteArray := ⟨fun h => ByteArray.ext (EncInj.inj (one_inj h))⟩

theorem gives_eq [Enc α] [EncInj α] {a b : α} {p : Prop} [Decidable p] (hp : p ↔ a = b) (w : Val)
    (h : Prim.Gives .eq [enc a, enc b] w) : w = enc (decide p) := by
  generalize hx : enc a = x at h
  generalize hy : enc b = y at h
  cases h with
  | same => have := EncInj.inj (hx.trans hy.symm); rw [decide_eq_true (hp.mpr this)]; rfl
  | other _ _ ne =>
    rw [decide_eq_false]; · rfl
    · intro e; exact ne (by rw [← hx, ← hy, hp.mp e])
end Machine
