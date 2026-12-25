-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Renaming

/-! Terms numbered up to a renaming of their loose variables that keeps the order. The checker gives two
terms one number if their parts have the same numbers and if the variables of each part have the same
ranks among those of the whole. Here it is proved that such terms are the same term as soon as their
variables, taken in order, have the same values, and that no terms with other numbers always are. -/

namespace Reuse

open Term

/-! ### Ranks -/

/-- How many members of the set are below the number. -/
def rank (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => rank S i + if S i then 1 else 0

theorem rank_mono {S : Nat → Bool} {i j : Nat} (h : i ≤ j) : rank S i ≤ rank S j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem rank_lt {S : Nat → Bool} {i j : Nat} (hi : S i = true) (h : i < j) : rank S i < rank S j := by
  have := rank_mono (S := S) (show i + 1 ≤ j from h)
  simp only [rank, hi, ite_true] at this; omega

theorem rank_inj {S : Nat → Bool} {i j : Nat} (hi : S i = true) (hj : S j = true) (h : rank S i = rank S j) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · have := rank_lt hi hl; omega
  · rfl
  · have := rank_lt hj hl; omega

/-- The ranks that the members of `P` have in `S`. The checker makes this set by one bit extract. -/
def RanksIn (S P : Nat → Bool) (r : Nat) : Prop := ∃ i, P i = true ∧ rank S i = r

/-- The rank in a part, read off from the ranks that the part has in the whole. -/
theorem rank_part {S P : Nat → Bool} [DecidablePred (RanksIn S P)] (hP : ∀ i, P i = true → S i = true) :
    ∀ i, rank (fun r => decide (RanksIn S P r)) (rank S i) = rank P i
  | 0 => rfl
  | i + 1 => by
    have ih := rank_part hP i
    by_cases hs : S i = true
    · have : decide (RanksIn S P (rank S i)) = P i := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact ⟨fun ⟨j, hj, he⟩ => rank_inj (hP j hj) hs he ▸ hj, fun h => ⟨i, h, rfl⟩⟩
      simp only [rank, hs, ite_true, ih, this]
    · have hp : P i = false := by
        cases h : P i with
        | false => rfl
        | true => exact absurd (hP i h) hs
      simp only [rank, hs, hp, Bool.false_eq_true, ite_false, Nat.add_zero, ih]

/-- Ranks in the whole set give the ranks in the part. -/
theorem ranks_decide {S P S' P' : Nat → Bool} (hP : ∀ i, P i = true → S i = true) (hP' : ∀ i, P' i = true → S' i = true)
    (same : ∀ r, RanksIn S P r ↔ RanksIn S' P' r) {i j : Nat} (hi : P i = true) (hj : P' j = true)
    (h : rank P i = rank P' j) : rank S i = rank S' j := by
  classical
  let R : Nat → Bool := fun r => decide (RanksIn S P r)
  let R' : Nat → Bool := fun r => decide (RanksIn S' P' r)
  have hR : R = R' := by funext r; simp only [R, R', same r]
  have h1 : rank R (rank S i) = rank R (rank S' j) := by
    rw [show rank R (rank S i) = rank P i from rank_part hP i, hR, show rank R' (rank S' j) = rank P' j from rank_part hP' j, h]
  have m1 : R (rank S i) = true := by simp only [R, decide_eq_true_eq]; exact ⟨i, hi, rfl⟩
  have m2 : R (rank S' j) = true := by simp only [R, decide_eq_true_eq]; exact (same _).mpr ⟨j, hj, rfl⟩
  exact rank_inj m1 m2 h1

/-! ### Terms -/

/-- Whether the term reads the loose variable. -/
def reads : Term → Nat → Bool
  | .bvar i, j => i == j
  | .loc _ _, _ => false
  | .sort _, _ => false
  | .const _ _, _ => false
  | .app f a, j => reads f j || reads a j
  | .lam A b, j => reads A j || reads b (j + 1)
  | .pi A B, j => reads A j || reads B (j + 1)
  | .letE A v b, j => reads A j || reads v j || reads b (j + 1)

/-- The function for a body: its own variable stays. -/
def under (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

/-- Renames the loose variables. -/
def move (f : Nat → Nat) : Term → Term
  | .bvar i => .bvar (f i)
  | .loc i T => .loc i T
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app g a => .app (move f g) (move f a)
  | .lam A b => .lam (move f A) (move (under f) b)
  | .pi A B => .pi (move f A) (move (under f) B)
  | .letE A v b => .letE (move f A) (move f v) (move (under f) b)

/-- The values for a body. -/
def bind (v : Nat → Term) : Nat → Term
  | 0 => .bvar 0
  | i + 1 => up 1 0 (v i)

/-- The term with values for its loose variables. -/
def close (v : Nat → Term) : Term → Term
  | .bvar i => v i
  | .loc i T => .loc i T
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (close v f) (close v a)
  | .lam A b => .lam (close v A) (close (bind v) b)
  | .pi A B => .pi (close v A) (close (bind v) B)
  | .letE A w b => .letE (close v A) (close v w) (close (bind v) b)

theorem move_congr : ∀ {t : Term} {f g : Nat → Nat}, (∀ i, reads t i = true → f i = g i) → move f t = move g t := by
  intro t
  have body : ∀ {b : Term} {f g : Nat → Nat}, (∀ i, reads b (i + 1) = true → f i = g i) →
      ∀ i, reads b i = true → under f i = under g i := by
    intro b f g h i hi
    cases i with
    | zero => rfl
    | succ i => simp only [under, h i hi]
  induction t with
  | bvar i => intro f g h; simp only [move, h i (by simp [reads])]
  | loc | sort | const => intros; rfl
  | app a b ha hb =>
    intro f g h; simp only [reads, Bool.or_eq_true] at h
    simp only [move, ha fun i hi => h i (.inl hi), hb fun i hi => h i (.inr hi)]
  | lam a b ha hb | pi a b ha hb =>
    intro f g h; simp only [reads, Bool.or_eq_true] at h
    simp only [move, ha fun i hi => h i (.inl hi), hb (body fun i hi => h i (.inr hi))]
  | letE a c b ha hc hb =>
    intro f g h; simp only [reads, Bool.or_eq_true] at h
    simp only [move, ha fun i hi => h i (.inl (.inl hi)), hc fun i hi => h i (.inl (.inr hi)),
      hb (body fun i hi => h i (.inr hi))]

theorem under_comp (f g : Nat → Nat) : under f ∘ under g = under (f ∘ g) := by
  funext i; cases i <;> rfl

theorem move_move : ∀ (t : Term) (f g : Nat → Nat), move f (move g t) = move (f ∘ g) t := by
  intro t; induction t <;> intro f g <;> simp_all [move, under_comp]

theorem reads_move : ∀ {t : Term} {f : Nat → Nat} {j : Nat}, reads (move f t) j = true ↔ ∃ i, reads t i = true ∧ f i = j := by
  intro t
  have body : ∀ {b : Term} {f : Nat → Nat} {j : Nat}, (∃ i, reads b i = true ∧ under f i = j + 1) ↔
      ∃ i, reads b (i + 1) = true ∧ f i = j := by
    intro b f j
    constructor
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero => simp [under] at he
      | succ i => exact ⟨i, hi, by simpa [under] using he⟩
    · rintro ⟨i, hi, he⟩; exact ⟨i + 1, hi, by simp [under, he]⟩
  induction t <;> intro f j
  case bvar i => simp [move, reads]
  case loc | sort | const => simp [move, reads]
  case app a b ha hb =>
    simp only [move, reads, Bool.or_eq_true, ha, hb]
    constructor
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩) <;> exact ⟨i, by simp [h], e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  case lam a b ha hb =>
    simp only [move, reads, Bool.or_eq_true, ha, hb, body]
    constructor
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩) <;> exact ⟨i, by simp [h], e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  case pi a b ha hb =>
    simp only [move, reads, Bool.or_eq_true, ha, hb, body]
    constructor
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩) <;> exact ⟨i, by simp [h], e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  case letE a c b ha hc hb =>
    simp only [move, reads, Bool.or_eq_true, ha, hc, hb, body]
    constructor
    · rintro ((⟨i, h, e⟩ | ⟨i, h, e⟩) | ⟨i, h, e⟩) <;> exact ⟨i, by simp [h], e⟩
    · rintro ⟨i, (h | h) | h, e⟩
      · exact .inl (.inl ⟨i, h, e⟩)
      · exact .inl (.inr ⟨i, h, e⟩)
      · exact .inr ⟨i, h, e⟩

/-- The shape of a term: each loose variable is replaced by its rank. Two terms have the same shape
exactly if one is the other with its variables renamed in order. The number stands for this. -/
def shape (t : Term) : Term := move (rank (reads t)) t

theorem reads_shape {t : Term} {r : Nat} : reads (shape t) r = true ↔ RanksIn (reads t) (reads t) r := reads_move

/-- A renaming of a term is a function of its shape and of what each rank becomes. -/
theorem move_of_shape {t s : Term} (h : shape t = shape s) {f g : Nat → Nat}
    (fits : ∀ i j, reads t i = true → reads s j = true → rank (reads t) i = rank (reads s) j → f i = g j) :
    move f t = move g s := by
  classical
  let F : Nat → Nat := fun r => if hr : RanksIn (reads t) (reads t) r then f hr.choose else 0
  have back : ∀ i, reads t i = true → f i = F (rank (reads t) i) := by
    intro i hi
    have hr : RanksIn (reads t) (reads t) (rank (reads t) i) := ⟨i, hi, rfl⟩
    simp only [F, dite_eq_left hr]
    exact congrArg _ (rank_inj hi hr.choose_spec.1 hr.choose_spec.2.symm)
  have forth : ∀ j, reads s j = true → g j = F (rank (reads s) j) := by
    intro j hj
    have hr : RanksIn (reads t) (reads t) (rank (reads s) j) := by
      rw [← reads_shape, h, reads_shape]; exact ⟨j, hj, rfl⟩
    obtain ⟨i, hi, he⟩ := hr
    rw [← he, ← back i hi, fits i j hi hj he]
  calc move f t = move (F ∘ rank (reads t)) t := move_congr back
    _ = move F (shape t) := (move_move _ _ _).symm
    _ = move F (shape s) := by rw [h]
    _ = move (F ∘ rank (reads s)) s := move_move _ _ _
    _ = move g s := (move_congr forth).symm

/-- One part of a term, given its shape and its ranks in the whole. -/
theorem part_same {S S' : Nat → Bool} {t s : Term} (ht : ∀ i, reads t i = true → S i = true)
    (hs : ∀ i, reads s i = true → S' i = true) (h : shape t = shape s)
    (ranks : ∀ r, RanksIn S (reads t) r ↔ RanksIn S' (reads s) r) : move (rank S) t = move (rank S') s :=
  move_of_shape h fun _ _ hi hj he => ranks_decide ht hs ranks hi hj he

theorem part_only {S S' : Nat → Bool} {t s : Term} (ht : ∀ i, reads t i = true → S i = true)
    (hs : ∀ i, reads s i = true → S' i = true) (h : move (rank S) t = move (rank S') s) :
    shape t = shape s ∧ ∀ r, RanksIn S (reads t) r ↔ RanksIn S' (reads s) r := by
  have ranks : ∀ r, RanksIn S (reads t) r ↔ RanksIn S' (reads s) r := by
    intro r; rw [RanksIn, RanksIn, ← reads_move, ← reads_move, h]
  refine ⟨?_, ranks⟩
  classical
  -- The shape is again a renaming of either side: by the rank in the part.
  have again : ∀ {S : Nat → Bool} {t : Term}, (∀ i, reads t i = true → S i = true) →
      move (rank fun r => decide (RanksIn S (reads t) r)) (move (rank S) t) = shape t := by
    intro S t ht
    rw [move_move]
    exact move_congr fun i _ => rank_part ht i
  rw [← again ht, ← again hs, h]
  congr 2; funext r; simp only [ranks r]

/-! ### The comparison that the checker makes -/

/-- The variables of a binder as its body sees them: its own one, and the others moved by one. -/
def inside (S : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => S i

theorem rank_inside (S : Nat → Bool) : ∀ i, rank (inside S) i = under (rank S) i
  | 0 => rfl
  | 1 => by simp [rank, inside, under]
  | i + 2 => by
    have h : rank (inside S) (i + 1) = rank S i + 1 := rank_inside S (i + 1)
    change rank (inside S) (i + 1) + (if S i = true then 1 else 0) = rank S i + (if S i = true then 1 else 0) + 1
    omega

/-- **An application.** It has the shape of another one exactly if the parts have and their variables
have the same ranks. -/
theorem app_shape {f a g b : Term} : shape (.app f a) = shape (.app g b) ↔
    (shape f = shape g ∧ ∀ r, RanksIn (reads (.app f a)) (reads f) r ↔ RanksIn (reads (.app g b)) (reads g) r) ∧
    (shape a = shape b ∧ ∀ r, RanksIn (reads (.app f a)) (reads a) r ↔ RanksIn (reads (.app g b)) (reads b) r) := by
  have l : ∀ {x y : Term} i, reads x i = true → reads (.app x y) i = true := fun i h => by simp [reads, h]
  have r : ∀ {x y : Term} i, reads y i = true → reads (.app x y) i = true := fun i h => by simp [reads, h]
  constructor
  · intro h
    simp only [shape, move, Term.app.injEq] at h
    exact ⟨part_only l l h.1, part_only r r h.2⟩
  · rintro ⟨⟨h1, r1⟩, h2, r2⟩
    simp only [shape, move, Term.app.injEq]
    exact ⟨part_same l l h1 r1, part_same r r h2 r2⟩

/-- **A binder.** The ranks of the body are those among the variables that it sees. -/
theorem lam_shape {A b B c : Term} : shape (.lam A b) = shape (.lam B c) ↔
    (shape A = shape B ∧ ∀ r, RanksIn (reads (.lam A b)) (reads A) r ↔ RanksIn (reads (.lam B c)) (reads B) r) ∧
    (shape b = shape c ∧ ∀ r, RanksIn (inside (reads (.lam A b))) (reads b) r ↔
      RanksIn (inside (reads (.lam B c))) (reads c) r) := by
  have l : ∀ {x y : Term} i, reads x i = true → reads (.lam x y) i = true := fun i h => by simp [reads, h]
  have r : ∀ {x y : Term} i, reads y i = true → inside (reads (.lam x y)) i = true := by
    intro x y i h; cases i <;> simp [inside, reads, h]
  have e : ∀ S : Nat → Bool, under (rank S) = rank (inside S) := fun S => funext fun i => (rank_inside S i).symm
  constructor
  · intro h
    simp only [shape, move, Term.lam.injEq, e] at h
    exact ⟨part_only l l h.1, part_only r r h.2⟩
  · rintro ⟨⟨h1, r1⟩, h2, r2⟩
    simp only [shape, move, Term.lam.injEq, e]
    exact ⟨part_same l l h1 r1, part_same r r h2 r2⟩

theorem pi_shape {A b B c : Term} : shape (.pi A b) = shape (.pi B c) ↔
    (shape A = shape B ∧ ∀ r, RanksIn (reads (.pi A b)) (reads A) r ↔ RanksIn (reads (.pi B c)) (reads B) r) ∧
    (shape b = shape c ∧ ∀ r, RanksIn (inside (reads (.pi A b))) (reads b) r ↔
      RanksIn (inside (reads (.pi B c))) (reads c) r) := by
  have h : shape (.pi A b) = shape (.pi B c) ↔ shape (.lam A b) = shape (.lam B c) := by
    simp only [shape, move, Term.pi.injEq, Term.lam.injEq]; rfl
  exact h.trans lam_shape

/-! ### What equal numbers are good for -/

theorem close_congr : ∀ {t : Term} {v w : Nat → Term}, (∀ i, reads t i = true → v i = w i) → close v t = close w t := by
  intro t
  have body : ∀ {b : Term} {v w : Nat → Term}, (∀ i, reads b (i + 1) = true → v i = w i) →
      ∀ i, reads b i = true → bind v i = bind w i := by
    intro b v w h i hi
    cases i with
    | zero => rfl
    | succ i => simp only [bind, h i hi]
  induction t with
  | bvar i => intro v w h; exact h i (by simp [reads])
  | loc | sort | const => intros; rfl
  | app a b ha hb =>
    intro v w h; simp only [reads, Bool.or_eq_true] at h
    simp only [close, ha fun i hi => h i (.inl hi), hb fun i hi => h i (.inr hi)]
  | lam a b ha hb | pi a b ha hb =>
    intro v w h; simp only [reads, Bool.or_eq_true] at h
    simp only [close, ha fun i hi => h i (.inl hi), hb (body fun i hi => h i (.inr hi))]
  | letE a c b ha hc hb =>
    intro v w h; simp only [reads, Bool.or_eq_true] at h
    simp only [close, ha fun i hi => h i (.inl (.inl hi)), hc fun i hi => h i (.inl (.inr hi)),
      hb (body fun i hi => h i (.inr hi))]

theorem close_move : ∀ (t : Term) (v : Nat → Term) (f : Nat → Nat), close v (move f t) = close (v ∘ f) t := by
  intro t
  have body : ∀ (v : Nat → Term) (f : Nat → Nat), bind v ∘ under f = bind (v ∘ f) := by
    intro v f; funext i; cases i <;> rfl
  induction t <;> intro v f <;> simp_all [move, close]

/-- The values that a term reads, by rank. Equal lists of captured values are this. -/
def Captures (t s : Term) (v w : Nat → Term) : Prop :=
  ∀ i j, reads t i = true → reads s j = true → rank (reads t) i = rank (reads s) j → v i = w j

/-- **Equal numbers and equal captured values: the same term.** So one closure serves both. -/
theorem shape_sound {t s : Term} {v w : Nat → Term} (h : shape t = shape s) (hv : Captures t s v w) :
    close v t = close w s := by
  classical
  let F : Nat → Term := fun r => if hr : RanksIn (reads t) (reads t) r then v hr.choose else .bvar 0
  have back : ∀ i, reads t i = true → v i = F (rank (reads t) i) := by
    intro i hi
    have hr : RanksIn (reads t) (reads t) (rank (reads t) i) := ⟨i, hi, rfl⟩
    simp only [F, dite_eq_left hr]
    exact congrArg _ (rank_inj hi hr.choose_spec.1 hr.choose_spec.2.symm)
  have forth : ∀ j, reads s j = true → w j = F (rank (reads s) j) := by
    intro j hj
    have hr : RanksIn (reads t) (reads t) (rank (reads s) j) := by
      rw [← reads_shape, h, reads_shape]; exact ⟨j, hj, rfl⟩
    obtain ⟨i, hi, he⟩ := hr
    rw [← he, ← back i hi, hv i j hi hj he]
  calc close v t = close (F ∘ rank (reads t)) t := close_congr back
    _ = close F (shape t) := (close_move _ _ _).symm
    _ = close F (shape s) := by rw [h]
    _ = close (F ∘ rank (reads s)) s := close_move _ _ _
    _ = close w s := (close_congr forth).symm

/-- The fresh variables that take the shape apart again. -/
def fresh (r : Nat) : Term := .loc r (.sort .zero)

theorem fresh_up {n c r : Nat} : up n c (fresh r) = fresh r := rfl

theorem close_fresh : ∀ {t s : Term}, NoLocals t → NoLocals s → ∀ d,
    close (fun i => if i < d then .bvar i else fresh (i - d)) t =
      close (fun i => if i < d then .bvar i else fresh (i - d)) s → t = s := by
  intro t
  have body : ∀ d, bind (fun i => if i < d then .bvar i else fresh (i - d)) =
      fun i => if i < d + 1 then .bvar i else fresh (i - (d + 1)) := by
    intro d; funext i
    cases i with
    | zero => simp [bind]
    | succ i =>
      simp only [bind, Nat.succ_lt_succ_iff]
      split
      · simp [up]
      · simp [fresh_up]
  have leaf : ∀ d i, (if i < d then Term.bvar i else fresh (i - d)) = .bvar i ∨
      ∃ r, (if i < d then Term.bvar i else fresh (i - d)) = fresh r := by
    intro d i; split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  induction t with
  | bvar i =>
    intro s _ hs d h
    cases s <;> simp only [close, NoLocals] at h hs
    case bvar j =>
      by_cases hi : i < d <;> by_cases hj : j < d <;> simp_all [fresh] <;> omega
    all_goals rcases leaf d i with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
  | loc => intro s ht; exact ht.elim
  | sort l =>
    intro s _ hs d h
    cases s <;> simp only [close, NoLocals] at h hs <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case sort => rfl
  | const c ls =>
    intro s _ hs d h
    cases s <;> simp only [close, NoLocals] at h hs <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case const => rfl
  | app a b ha hb =>
    intro s ht hs d h
    cases s <;> simp only [close, NoLocals] at h hs ht <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case app => simp only [Term.app.injEq] at h; rw [ha ht.1 hs.1 d h.1, hb ht.2 hs.2 d h.2]
  | lam a b ha hb =>
    intro s ht hs d h
    cases s <;> simp only [close, NoLocals, body] at h hs ht <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case lam => simp only [Term.lam.injEq] at h; rw [ha ht.1 hs.1 d h.1, hb ht.2 hs.2 (d + 1) h.2]
  | pi a b ha hb =>
    intro s ht hs d h
    cases s <;> simp only [close, NoLocals, body] at h hs ht <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case pi => simp only [Term.pi.injEq] at h; rw [ha ht.1 hs.1 d h.1, hb ht.2 hs.2 (d + 1) h.2]
  | letE a c b ha hc hb =>
    intro s ht hs d h
    cases s <;> simp only [close, NoLocals, body] at h hs ht <;> try cases h
    case bvar j => rcases leaf d j with e | ⟨_, e⟩ <;> rw [e] at h <;> simp [fresh] at h
    case letE =>
      simp only [Term.letE.injEq] at h
      rw [ha ht.1 hs.1 d h.1, hc ht.2.1 hs.2.1 d h.2.1, hb ht.2.2 hs.2.2 (d + 1) h.2.2]

theorem noLocals_move : ∀ {t : Term} {f : Nat → Nat}, NoLocals t → NoLocals (move f t) := by
  intro t; induction t <;> intro f h <;> simp_all [move, NoLocals]

/-- **No wider numbers.** Two terms without variables of the checker that have different shapes differ
under some values, although both capture the same ones in the same order. -/
theorem shape_widest {t s : Term} (ht : NoLocals t) (hs : NoLocals s) (h : shape t ≠ shape s) :
    ∃ v w, Captures t s v w ∧ close v t ≠ close w s := by
  refine ⟨fresh ∘ rank (reads t), fresh ∘ rank (reads s), fun i j _ _ he => by simp [he], fun he => h ?_⟩
  rw [← close_move, ← close_move] at he
  exact close_fresh (noLocals_move ht) (noLocals_move hs) 0 (by simpa [shape] using he)

/-- Without the ranks the parts are not enough: `f x y` and `f y x` have parts of the same shapes. -/
theorem ranks_needed : ∃ f a g b : Term, shape f = shape g ∧ shape a = shape b ∧ shape (.app f a) ≠ shape (.app g b) :=
  ⟨.app (.const 0 []) (.bvar 0), .bvar 1, .app (.const 0 []) (.bvar 1), .bvar 0, by decide, by decide, by decide⟩

/-- Without its own variable a body is not enough: `fun x => x` and `fun x => y` have it of one shape. -/
theorem bound_needed : ∃ A b c : Term, shape b = shape c ∧ shape (.lam A b) ≠ shape (.lam A c) :=
  ⟨.sort .zero, .bvar 0, .bvar 1, by decide, by decide⟩

end Reuse
