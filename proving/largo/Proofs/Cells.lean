-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetBits
import Language
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! Which value a number stands for. -/
namespace Loop
open Machine (Val)

theorem slt_of {x y : BitVec 32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) : x.slt y = decide (x.toNat < y.toNat) := slt_small x y (by omega) (by omega)
theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem getElem?_of_getD {α : Type} {a : Array α} {i : Nat} (h : i < a.size) (d : α) : a[i]? = some (a.getD i d) := by simp [Array.getD, h]
theorem slt_zero (x : BitVec 32) : x.slt 0#32 = decide (2 ^ 31 ≤ x.toNat) := by
  rw [Bool.eq_iff_iff]; simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, decide_eq_true_eq]; simp; split <;> omega

/-! ### Values in cells -/

mutual
/-- With these cells and large numbers, `i` stands for this value. -/
def At (V : Nat → Option (BitVec 32)) (L : Nat → Option BigInteger) : Val → BitVec 32 → Prop
  | .num n, i => (n < 2 ^ 30 ∧ i = ~~~(BitVec.ofNat 32 n)) ∨
      (2 ^ 30 ≤ n ∧ i.toNat < 2 ^ 31 ∧ V (i.toNat + 1) = some 0#32 ∧ ∃ (k : Nat) (b : BigInteger), k < 2 ^ 31 ∧ V i.toNat = some (~~~(BitVec.ofNat 32 k)) ∧ L k = some b ∧ b.value = n)
  | .con t vs, i => i.toNat < 2 ^ 31 ∧ t < 2 ^ 22 ∧ vs.length < 256 ∧ V i.toNat = some (BitVec.ofNat 32 (t * 256 + vs.length)) ∧ V (i.toNat + 1) = some (known (.con t vs)) ∧ Cells V L vs (i.toNat + 2)
/-- From the place `p` on stand the numbers of these values. -/
def Cells (V : Nat → Option (BitVec 32)) (L : Nat → Option BigInteger) : List Val → Nat → Prop
  | [], _ => True
  | v :: vs, p => (∃ c, V p = some c ∧ At V L v c) ∧ Cells V L vs (p + 1)
end

/-- What there was is still there. -/
def Sub {α : Type} (V W : Nat → Option α) : Prop := ∀ p c, V p = some c → W p = some c

variable {V W : Nat → Option (BitVec 32)} {L M : Nat → Option BigInteger}
mutual
theorem At.more (h : Sub V W) (g : Sub L M) : ∀ {v : Val} {i : BitVec 32}, At V L v i → At W M v i
  | .num n, i, a => by
    simp only [At] at *
    rcases a with a | ⟨a, b, c, k, x, d, e, f, z⟩
    · exact .inl a
    · exact .inr ⟨a, b, h _ _ c, k, x, d, h _ _ e, g _ _ f, z⟩
  | .con t vs, i, a => by
    simp only [At] at *
    obtain ⟨a, b, c, d, e, f⟩ := a
    exact ⟨a, b, c, h _ _ d, h _ _ e, Cells.more h g f⟩
theorem Cells.more (h : Sub V W) (g : Sub L M) : ∀ {vs : List Val} {p : Nat}, Cells V L vs p → Cells W M vs p
  | [], _, _ => trivial
  | _ :: _, _, ⟨⟨c, a, b⟩, d⟩ => ⟨⟨c, h _ _ a, At.more h g b⟩, Cells.more h g d⟩
end

theorem head_eq {t s n m : Nat} (ht : t < 2 ^ 22) (hs : s < 2 ^ 22) (hn : n < 256) (hm : m < 256) (h : BitVec.ofNat 32 (t * 256 + n) = BitVec.ofNat 32 (s * 256 + m)) : t = s ∧ n = m := by
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat (by omega), toNat_ofNat (by omega)] at this; omega
theorem not_head {t n k : Nat} (ht : t < 2 ^ 22) (hn : n < 256) (hk : k < 2 ^ 31) (h : BitVec.ofNat 32 (t * 256 + n) = ~~~(BitVec.ofNat 32 k)) : False := by
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat (by omega), BitVec.toNat_not, toNat_ofNat (by omega)] at this; omega
theorem not_small {i : BitVec 32} {n : Nat} (hn : n < 2 ^ 30) (hi : i.toNat < 2 ^ 31) (h : i = ~~~(BitVec.ofNat 32 n)) : False := by
  subst h; rw [BitVec.toNat_not, toNat_ofNat (by omega)] at hi; omega
theorem not_inj {n m : Nat} (hn : n < 2 ^ 31) (hm : m < 2 ^ 31) (h : ~~~(BitVec.ofNat 32 n) = ~~~(BitVec.ofNat 32 m)) : n = m := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_not, BitVec.toNat_not, toNat_ofNat (by omega), toNat_ofNat (by omega)] at this; omega

mutual
theorem At.same : ∀ {v w : Val} {i : BitVec 32}, At V L v i → At V L w i → v = w
  | .num n, .num m, i, a, b => by
    simp only [At] at a b
    rcases a with ⟨a, rfl⟩ | ⟨a, a1, a2, k, x, a3, a4, a5, a6⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b1, b2, l, y, b3, b4, b5, b6⟩
    · rw [not_inj (by omega) (by omega) b']
    · exact (not_small a b1 rfl).elim
    · exact (not_small b a1 b').elim
    · rw [a4] at b4; have := not_inj a3 b3 (Option.some.inj b4); subst this; rw [a5] at b5; cases b5; rw [a6] at b6; rw [Int.ofNat_inj.mp b6]
  | .con t vs, .con s ws, i, a, b => by
    simp only [At] at a b
    obtain ⟨a1, a2, a3, a4, _, a5⟩ := a; obtain ⟨b1, b2, b3, b4, _, b5⟩ := b
    rw [a4] at b4; obtain ⟨rfl, e⟩ := head_eq a2 b2 a3 b3 (Option.some.inj b4)
    rw [Cells.same a5 b5 e]
  | .num n, .con t vs, i, a, b => by
    simp only [At] at a b
    obtain ⟨b1, b2, b3, b4, _, b5⟩ := b
    rcases a with ⟨a, a'⟩ | ⟨a, a1, a2, k, x, a3, a4, a5, a6⟩
    · exact (not_small a b1 a').elim
    · rw [a4] at b4; exact (not_head b2 b3 a3 (Option.some.inj b4).symm).elim
  | .con t vs, .num n, i, b, a => by
    simp only [At] at a b
    obtain ⟨b1, b2, b3, b4, _, b5⟩ := b
    rcases a with ⟨a, a'⟩ | ⟨a, a1, a2, k, x, a3, a4, a5, a6⟩
    · exact (not_small a b1 a').elim
    · rw [a4] at b4; exact (not_head b2 b3 a3 (Option.some.inj b4).symm).elim
theorem Cells.same : ∀ {vs ws : List Val} {p : Nat}, Cells V L vs p → Cells V L ws p → vs.length = ws.length → vs = ws
  | [], [], _, _, _, _ => rfl
  | v :: vs, w :: ws, p, ⟨⟨c, a1, a2⟩, a3⟩, ⟨⟨d, b1, b2⟩, b3⟩, e => by
    rw [a1] at b1; cases b1
    rw [At.same a2 b2, Cells.same a3 b3 (by simpa using e)]
  | [], _ :: _, _, _, _, e | _ :: _, [], _, _, _, e => by simp at e
end
end Loop
