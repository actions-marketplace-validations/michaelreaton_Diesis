-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Terms
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What the private methods answer that the rules ask. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M}

/-! ### Going down a term -/

/-- An application without its last so many arguments. -/
inductive Taken (T : Table) : Nat → W → W → Prop
  | zero {t} : Taken T 0 t t
  | succ {n t r} : kind (T.node t) = 5#32 → Taken T n (T.node t).First r → Taken T (n + 1) t r

/-- What stands under so many binders of this kind. -/
inductive Below (T : Table) (k : W) : Nat → W → W → Prop
  | zero {t} : Below T k 0 t t
  | succ {n t r} : kind (T.node t) = k → Below T k n (T.node t).Second r → Below T k (n + 1) t r

/-- Two applications without their last so many arguments, which are the same. -/
inductive Both (T : Table) : Nat → W → W → W → W → Prop
  | zero {l r} : Both T 0 l r l r
  | succ {n l r f g} : kind (T.node l) = 5#32 → kind (T.node r) = 5#32 → (T.node l).Second = (T.node r).Second → Both T n (T.node l).First (T.node r).First f g → Both T (n + 1) l r f g

variable {T : Table}
theorem Taken.snoc {n t r} (h : Taken T n t r) (k : kind (T.node r) = 5#32) : Taken T (n + 1) t (T.node r).First := by
  induction h with
  | zero => exact .succ k .zero
  | succ k' _ ih => exact .succ k' (ih k)
theorem Taken.one {n t r s} (h : Taken T n t r) (g : Taken T n t s) : r = s := by
  induction h with
  | zero => cases g; rfl
  | succ _ _ ih => cases g with | succ _ g => exact ih g
theorem Below.snoc {k n t r} (h : Below T k n t r) (e : kind (T.node r) = k) : Below T k (n + 1) t (T.node r).Second := by
  induction h with
  | zero => exact .succ e .zero
  | succ k' _ ih => exact .succ k' (ih e)
theorem Both.snoc {n l r f g} (h : Both T n l r f g) (k : kind (T.node f) = 5#32) (k' : kind (T.node g) = 5#32) (e : (T.node f).Second = (T.node g).Second) :
    Both T (n + 1) l r (T.node f).First (T.node g).First := by
  induction h with
  | zero => exact .succ k k' e .zero
  | succ a b c _ ih => exact .succ a b c (ih k k' e)
theorem Both.left {n l r f g} (h : Both T n l r f g) : Taken T n l f := by induction h with | zero => exact .zero | succ a _ _ _ ih => exact .succ a ih
theorem Both.right {n l r f g} (h : Both T n l r f g) : Taken T n r g := by induction h with | zero => exact .zero | succ _ a _ _ ih => exact .succ a ih

/-- The arguments that were taken off, and what is left. The last one is the first of the list. -/
theorem Taken.parts {n t r e} (h : Taken T n t r) (x : Ex T nm t e) : ∃ f as, Ex T nm r f ∧ Last T nm n t as ∧ e = mkAppN f as.reverse := by
  induction h generalizing e with
  | zero => exact ⟨e, [], x, .zero, rfl⟩
  | succ k _ ih =>
    cases x with
    | app _ xf xa =>
      obtain ⟨f, as, a, b, c⟩ := ih xf
      refine ⟨f, _ :: as, a, .succ (.inl k) xa b, ?_⟩
      rw [List.reverse_cons, mkAppN_append, ← c]; rfl
    | _ => simp_all

/-- How many arguments an application has. -/
def argumentsOf (x : N) : W := if kind x = 5#32 then x.Third else 0#32

theorem Good.oneLess (g : Good nm D env m) {t : W} (h : 0 < (argumentsOf (node m t)).toNat) :
    kind (node m t) = 5#32 ∧ (argumentsOf (node m t)).toNat < 2 ^ 31 ∧ (argumentsOf (node m (node m t).First)).toNat + 1 = (argumentsOf (node m t)).toNat := by
  unfold argumentsOf at h ⊢
  split at h
  · rename_i five
    rw [ite_eq_left five]
    obtain ⟨e, x, o⟩ := g.isTerm (t := t) (by rw [five]; decide)
    obtain ⟨n, s⟩ := o.arguments five
    refine ⟨five, s, ?_⟩
    cases x with
    | app _ xf xa =>
      simp only [getAppArgs, List.length_append, List.length_singleton] at n
      split
      · rename_i five'
        obtain ⟨e', x', o'⟩ := g.isTerm (t := (node m t).First) (by rw [five']; decide)
        rw [n, (o'.arguments five').1, x'.one xf]
      · rename_i five'; rw [n, xf.noArguments five']; rfl
    | _ => simp_all
  · simp at h

theorem Good.countSmall (g : Good nm D env m) (t : W) : (argumentsOf (node m t)).toNat < 2 ^ 31 := by
  rcases Nat.eq_zero_or_pos (argumentsOf (node m t)).toNat with h | h
  · omega
  · exact (g.oneLess h).2.1

theorem next_nat {i n : W} (hn : n.toNat < 2 ^ 31) (hi : i.toNat ≤ n.toNat) (h : i.slt n = true) : i.toNat < n.toNat ∧ (i + 1#32).toNat = i.toNat + 1 := by
  have := range32 i; have := range32 n
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at h
  exact ⟨by omega, by rw [BitVec.toNat_add]; simp; omega⟩
theorem last_nat {i n : W} (hn : n.toNat < 2 ^ 31) (hi : i.toNat ≤ n.toNat) (h : ¬i.slt n = true) : i.toNat = n.toNat := by
  have := range32 i; have := range32 n
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at h
  omega
theorem slt_zero {n : W} (h : ¬n.slt 0#32 = true) : n.toNat < 2 ^ 31 := by
  have := range32 n
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (0#32).toInt = 0 from rfl] at h; omega
theorem not_slt {a b : W} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) (h : ¬a.slt b = true) : b.toNat ≤ a.toNat := by
  have := range32 a; have := range32 b
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at h; omega

theorem arguments_is (g : Good nm D env m) (t : W) : m.Arguments t = .value (argumentsOf (node m t)) := by
  unfold Compiled.Diesis.Rules.Rules.Arguments argumentsOf; run g

theorem function_is (g : Good nm D env m) (t n : W) : (m.Function t n).ifReturns fun r => r = 0#32 ∨ n.toNat ≤ (argumentsOf (node m t)).toNat ∧ Taken (table m) n.toNat t r := by
  unfold Compiled.Diesis.Rules.Rules.Function
  simp only [arguments_is g, Outcome.value_bind]
  split
  · exact .inl rfl
  rename_i pos
  split
  · exact .inl rfl
  rename_i few
  have hn := slt_zero pos
  have hs := g.countSmall t
  have most := not_slt hs hn few
  refine loop_ifReturns (fun s => s.1.toNat ≤ n.toNat ∧ Taken (table m) s.1.toNat t s.2 ∧ (argumentsOf (node m s.2)).toNat + s.1.toNat = (argumentsOf (node m t)).toNat) ⟨by simp, .zero, by simp⟩ fun s h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold Compiled.Diesis.Rules.Rules.Function.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat hn h1 lt
    obtain ⟨five, _, less⟩ := g.oneLess (t := s.2) (by omega)
    change (Outcome.bind (m.Term s.2) _).ifReturns _
    run g
    exact ⟨by simp only [up]; omega, by simp only [up]; exact h2.snoc five, by simp only [up]; omega⟩
  · rename_i lt
    have := last_nat hn h1 lt
    exact .inr ⟨most, this ▸ h2⟩

theorem under_is (g : Good nm D env m) (k t n : W) (hn : n.toNat < 2 ^ 31) : (m.Under k t n).ifReturns fun r => r = 0#32 ∨ Below (table m) k n.toNat t r := by
  unfold Compiled.Diesis.Rules.Rules.Under
  refine loop_ifReturns (fun s => s.1.toNat ≤ n.toNat ∧ Below (table m) k s.1.toNat t s.2) ⟨by simp, .zero⟩ fun s h => ?_
  obtain ⟨h1, h2⟩ := h
  unfold Compiled.Diesis.Rules.Rules.Under.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat hn h1 lt
    change (Outcome.bind (m.Term s.2) _).ifReturns _
    run g
    split
    · rename_i e
      exact ⟨by simp only [up]; omega, by simp only [up]; exact h2.snoc e⟩
    · exact .inl rfl
  · rename_i lt
    exact .inr (last_nat hn h1 lt ▸ h2)

theorem sameArguments_is (g : Good nm D env m) (l r n : W) : (m.SameArguments l r n).ifReturns fun b => b = true → n.toNat < 2 ^ 31 ∧ ∃ f f', Both (table m) n.toNat l r f f' := by
  unfold Compiled.Diesis.Rules.Rules.SameArguments
  simp only [arguments_is g, Outcome.value_bind]
  split
  · exact nofun
  rename_i pos
  split
  · exact nofun
  rename_i few
  split
  · exact nofun
  rename_i few'
  have hn := slt_zero pos
  have most := not_slt (g.countSmall l) hn few
  have most' := not_slt (g.countSmall r) hn few'
  refine loop_ifReturns (fun s => s.1.toNat ≤ n.toNat ∧ Both (table m) s.1.toNat l r s.2.1 s.2.2 ∧ (argumentsOf (node m s.2.1)).toNat + s.1.toNat = (argumentsOf (node m l)).toNat ∧ (argumentsOf (node m s.2.2)).toNat + s.1.toNat = (argumentsOf (node m r)).toNat)
    ⟨by simp, .zero, by simp, by simp⟩ fun s h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Compiled.Diesis.Rules.Rules.SameArguments.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat hn h1 lt
    obtain ⟨five, _, less⟩ := g.oneLess (t := s.2.1) (by omega)
    obtain ⟨five', _, less'⟩ := g.oneLess (t := s.2.2) (by omega)
    change (Outcome.bind (m.Term s.2.1) fun a => Outcome.bind (m.Term s.2.2) _).ifReturns _
    run g
    split
    · rename_i e
      exact ⟨by simp only [up]; omega, by simp only [up]; exact h2.snoc five five' e, by simp only [up]; omega, by simp only [up]; omega⟩
    · exact nofun
  · rename_i lt
    exact fun _ => ⟨hn, _, _, last_nat hn h1 lt ▸ h2⟩
end Allegro
