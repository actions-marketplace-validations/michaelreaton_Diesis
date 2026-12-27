-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import ConLeche.Verify.Level
/-!
# Levels compared without tables

con-leche compares levels by a normal form in a hash table.  Here the pieces of a level are a list; the answers are the same,
since both are exact (`isEquiv_iff`, `leq_iff` and the separation theorem of con-leche, `listLe_complete`).
-/
namespace Machine
open ConLeche ConLeche.Level

/-- Both lists of names, those of the second not again. -/
def joined (a b : List Name) : List Name := a.filter (fun x => !b.contains x) ++ b
theorem holds_joined {φ : Name → Nat} {a b : List Name} : Holds φ (joined a b) ↔ Holds φ a ∧ Holds φ b := by
  simp only [Holds, joined, List.mem_append, List.mem_filter, List.contains_eq_mem]; grind

/-- A key under one more condition. -/
def under (c : List Name) (key : Key) : Key := (joined c key.1, key.2)
theorem pieceEval_under (φ : Name → Nat) (c : List Name) (key : Key) (k : Nat) :
    pieceEval φ (under c key) k = if Holds φ c then pieceEval φ key k else 0 := by
  obtain ⟨g, _ | y⟩ := key <;> simp only [under, pieceEval, holds_joined] <;> split <;> split <;> (try split) <;> grind

/-- One more piece, unless there is one that is always as large. -/
def addPiece (p : Key × Nat) (ps : List (Key × Nat)) : List (Key × Nat) :=
  if ps.any (fun q => pieceLe p.1 p.2 q.1 q.2) then ps else p :: ps
theorem evalList_addPiece (φ : Name → Nat) (p : Key × Nat) (ps : List (Key × Nat)) :
    evalList φ (addPiece p ps) = Max.max (pieceEval φ p.1 p.2) (evalList φ ps) := by
  unfold addPiece
  split
  · rename_i h
    simp only [List.any_eq_true] at h
    obtain ⟨q, hq, h⟩ := h
    have a := pieceLe_sound h φ
    have b := le_evalList_of_mem hq (φ := φ)
    omega
  · rfl

/-- All of these pieces, each under a condition. -/
def addUnder (c : List Name) (us : List (Key × Nat)) (ps : List (Key × Nat)) : List (Key × Nat) :=
  match us with
  | [] => ps
  | u :: us => addPiece (under c u.1, u.2) (addUnder c us ps)
theorem evalList_addUnder (φ : Name → Nat) (c : List Name) (us ps : List (Key × Nat)) :
    evalList φ (addUnder c us ps) = Max.max (if Holds φ c then evalList φ us else 0) (evalList φ ps) := by
  induction us with
  | nil => simp [addUnder, evalList]
  | cons u us ih =>
    simp only [addUnder, evalList_addPiece, ih, pieceEval_under, evalList]
    split <;> omega

/-- Where this piece is not zero. -/
def condition (key : Key) (k : Nat) : Option (List Name) :=
  match key.2 with
  | none => if k = 0 then none else some key.1
  | some x => some (joined [x] key.1)
theorem condition_holds (φ : Name → Nat) (key : Key) (k : Nat) :
    (∃ c, condition key k = some c ∧ Holds φ c) ↔ pieceEval φ key k ≠ 0 := by
  obtain ⟨g, _ | x⟩ := key
  · simp only [condition, pieceEval]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hg : Holds φ g <;> simp [hk, hg]
  · simp only [condition, pieceEval, Option.some.injEq, exists_eq_left', holds_joined]
    have : Holds φ [x] ↔ φ x ≠ 0 := by simp [Holds]
    rw [this]
    split
    · next h => exact ⟨fun _ => by omega, fun _ => h⟩
    · next h => exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩

/-- The pieces of `u` wherever one of `vs` is not zero. -/
def addWhere (us : List (Key × Nat)) (vs ps : List (Key × Nat)) : List (Key × Nat) :=
  match vs with
  | [] => ps
  | v :: vs => match condition v.1 v.2 with
    | some c => addUnder c us (addWhere us vs ps)
    | none => addWhere us vs ps
theorem evalList_addWhere (φ : Name → Nat) (us vs ps : List (Key × Nat)) :
    evalList φ (addWhere us vs ps) = Max.max (if evalList φ vs = 0 then 0 else evalList φ us) (evalList φ ps) := by
  induction vs with
  | nil => simp [addWhere, evalList]
  | cons v vs ih =>
    have h := condition_holds φ v.1 v.2
    have whole : evalList φ (v :: vs) = Max.max (pieceEval φ v.1 v.2) (evalList φ vs) := rfl
    simp only [addWhere]
    split
    · rename_i c e
      simp only [e, Option.some.injEq, exists_eq_left'] at h
      rw [evalList_addUnder, ih]
      by_cases g : Holds φ c
      · have := h.mp g
        have some : ¬evalList φ (v :: vs) = 0 := by omega
        simp only [g, some, ite_true, ite_false]; split <;> omega
      · have : pieceEval φ v.1 v.2 = 0 := Decidable.not_not.mp fun k => g (h.mpr k)
        have same : evalList φ (v :: vs) = evalList φ vs := by omega
        simp [g, same]
    · rename_i e
      have : pieceEval φ v.1 v.2 = 0 := Decidable.not_not.mp fun k => by have := h.mpr k; simp [e] at this
      have same : evalList φ (v :: vs) = evalList φ vs := by omega
      rw [ih, same]

/-- Every offset larger by one. -/
def raised : List (Key × Nat) → List (Key × Nat)
  | [] => []
  | p :: ps => (p.1, p.2 + 1) :: raised ps
theorem evalList_raised (φ : Name → Nat) (ps : List (Key × Nat)) :
    Max.max 1 (evalList φ (raised ps)) = evalList φ ps + 1 := by
  induction ps with
  | nil => simp [raised, evalList]
  | cons p ps ih =>
    simp only [raised, evalList]
    have : Max.max 1 (pieceEval φ p.1 (p.2 + 1)) = pieceEval φ p.1 p.2 + 1 := by
      obtain ⟨⟨g, _ | x⟩, k⟩ := p <;> simp only [pieceEval] <;> split <;> omega
    omega

/-- The pieces of a level. -/
def levelPieces : Level → List (Key × Nat)
  | .zero => []
  | .param x => [(([], some x), 0)]
  | .succ u => addPiece (([], none), 1) (raised (levelPieces u))
  | .max u v => addUnder [] (levelPieces u) (levelPieces v)
  | .imax u v => addWhere (levelPieces u) (levelPieces v) (levelPieces v)
theorem evalList_levelPieces (φ : Name → Nat) (l : Level) : evalList φ (levelPieces l) = eval φ l := by
  induction l with
  | zero => rfl
  | param x => simp only [levelPieces, evalList, pieceEval, eval, Holds]; simp; omega
  | succ u ih =>
    rw [levelPieces, evalList_addPiece, eval, ← ih, ← evalList_raised]
    simp [pieceEval, Holds]
  | max u v hu hv => rw [levelPieces, evalList_addUnder, hu, hv, eval]; simp [Holds]
  | imax u v hu hv => rw [levelPieces, evalList_addWhere, hu, hv, eval]; split <;> simp_all

/-- No constant piece is zero. -/
def Counts (ps : List (Key × Nat)) : Prop := ∀ p ∈ ps, p.1.2 = none → p.2 ≠ 0
theorem Counts.addPiece {p : Key × Nat} {ps : List (Key × Nat)} (hp : p.1.2 = none → p.2 ≠ 0) (h : Counts ps) : Counts (addPiece p ps) := by
  unfold Machine.addPiece; split
  · exact h
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h q hq
theorem Counts.addUnder {c : List Name} {us ps : List (Key × Nat)} (hu : Counts us) (h : Counts ps) : Counts (addUnder c us ps) := by
  induction us with
  | nil => exact h
  | cons u us ih => exact Counts.addPiece (hu u (by simp)) (ih fun q hq => hu q (by simp [hq]))
theorem Counts.addWhere {us vs ps : List (Key × Nat)} (hu : Counts us) (h : Counts ps) : Counts (addWhere us vs ps) := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    simp only [Machine.addWhere]; split
    · exact Counts.addUnder hu ih
    · exact ih
theorem counts_levelPieces (l : Level) : Counts (levelPieces l) := by
  induction l with
  | zero => intro p hp; cases hp
  | param x => intro p hp h; simp [levelPieces] at hp; subst hp; cases h
  | succ u ih =>
    refine Counts.addPiece (by simp) ?_
    generalize levelPieces u = ps
    induction ps with
    | nil => intro p hp; cases hp
    | cons q ps ih =>
      intro p hp no; rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact ih p hp no
  | max u v hu hv => exact Counts.addUnder hu hv
  | imax u v hu hv => exact Counts.addWhere hu hv

def smaller (l r : Level) : Bool := listLe (levelPieces l) (levelPieces r)
theorem smaller_iff {l r : Level} : smaller l r = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  constructor
  · intro h φ; have := listLe_sound h φ; rwa [evalList_levelPieces, evalList_levelPieces] at this
  · intro h; exact listLe_complete (counts_levelPieces l) fun φ => by rw [evalList_levelPieces, evalList_levelPieces]; exact h φ

theorem leq_eq (l r : Level) : Level.leq l r = (l == r || smaller l r) := by
  rw [Bool.eq_iff_iff, leq_iff, Bool.or_eq_true, smaller_iff]
  exact ⟨.inr, fun h => h.elim (fun e φ => by rw [eq_of_beq e]; exact Nat.le_refl _) id⟩
theorem isEquiv_eq (l r : Level) : Level.isEquiv l r = (l == r || (smaller l r && smaller r l)) := by
  rw [Bool.eq_iff_iff, isEquiv_iff, Bool.or_eq_true, Bool.and_eq_true, smaller_iff, smaller_iff]
  exact ⟨fun h => .inr ⟨fun φ => Nat.le_of_eq (h φ), fun φ => Nat.le_of_eq (h φ).symm⟩,
    fun h φ => h.elim (fun e => by rw [eq_of_beq e]) fun h => Nat.le_antisymm (h.1 φ) (h.2 φ)⟩
end Machine
