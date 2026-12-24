-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Renaming

/-! The reuse rule. An application was checked with the captured values `then_`. It comes back with
the values `now`. `accepts` is the comparison the checker makes, and `reuse_sound` says that what it
lets through holds. -/

namespace Reuse

open Term
open Statement (typed equal)

/-! ### The rule in general: a variable gives way to a term of its type -/

/-- What has to stay as it is: the type of a variable, or else the value itself. -/
def kept : Term → Term
  | .loc _ T => T
  | v => v

/-- What the proof needs of the two lists. The new value need not be a variable, two variables may
become one, and a kept value may name a new variable. -/
structure Replaced (W : World) (U : Nat → Prop) (n : Nat) (now then_ : List Term) : Prop where
  length : now.length = then_.length
  pair : ∀ p ∈ now.zip then_, p.1 = p.2 ∨
    ∃ j T, p.2 = .loc j T ∧ Below 0 p.1 ∧ Typed W U n [] p.1 T
  once : ∀ p ∈ now.zip then_, ∀ q ∈ now.zip then_, p.2 = q.2 → p.1 = q.1
  apart : ∀ p ∈ now.zip then_, ∀ q ∈ now.zip then_, q.1 ≠ q.2 → ∀ j T, q.2 = .loc j T → ¬ Names j T (kept p.2)

/-- The replacement that the two lists give. -/
def between (ps : List (Term × Term)) (j : Nat) (T : Term) : Option Term :=
  (ps.find? fun p => p.2 == .loc j T && p.1 != p.2).map (·.1)

theorem between_some {ps j T a} (h : between ps j T = some a) : (a, .loc j T) ∈ ps ∧ a ≠ .loc j T := by
  unfold between at h
  cases hf : ps.find? fun p => p.2 == .loc j T && p.1 != p.2 with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨x, y⟩ := p
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp [hf] at h hp
    obtain ⟨rfl, hne⟩ := hp
    subst h
    exact ⟨hm, hne⟩

theorem between_none {ps j T a} (h : between ps j T = none) (hm : (a, .loc j T) ∈ ps) : a = .loc j T := by
  unfold between at h
  simp only [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h _ hm
  simpa using this

variable {W : World} {U : Nat → Prop} {n : Nat} {now then_ : List Term}

theorem Replaced.keeps (h : Replaced W U n now then_) {p} (hp : p ∈ now.zip then_) :
    ren (between (now.zip then_)) (kept p.2) = kept p.2 := by
  refine ren_self fun i T hi => ?_
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨hm, hne⟩ := between_some ha
  exact h.apart p hp _ hm hne i T rfl

theorem Replaced.fits (h : Replaced W U n now then_) : Fits W U n (between (now.zip then_)) := by
  constructor
  · intro i T a ha
    obtain ⟨hm, hne⟩ := between_some ha
    rcases h.pair _ hm with h' | ⟨j, S, _, hb, _⟩
    · exact absurd h' hne
    · exact hb
  · intro i T a ha
    obtain ⟨hm, hne⟩ := between_some ha
    have hT : ren (between (now.zip then_)) T = T := h.keeps hm
    rcases h.pair _ hm with h' | ⟨j, S, heq, _, ht⟩
    · exact absurd h' hne
    · simp only [Term.loc.injEq] at heq
      rw [hT, heq.2]; exact ht

theorem Replaced.value (h : Replaced W U n now then_) {p} (hp : p ∈ now.zip then_) :
    ren (between (now.zip then_)) p.2 = p.1 := by
  have hk := h.keeps hp
  obtain ⟨a, b⟩ := p
  cases b with
  | loc j T =>
    simp only [kept] at hk
    simp only [ren]
    cases hb : between (now.zip then_) j T with
    | none => simp only [Option.getD_none, hk]; exact (between_none hb hp).symm
    | some c => exact h.once _ (between_some hb).1 _ hp rfl
  | _ =>
    rcases h.pair _ hp with h' | ⟨j, S, heq, _⟩
    · simp only [kept] at hk; rw [hk]; exact h'.symm
    · cases heq

theorem Replaced.values (h : Replaced W U n now then_) : then_.map (ren (between (now.zip then_))) = now := by
  refine List.ext_getElem (by simp [h.length]) fun i h1 h2 => ?_
  have h3 : i < then_.length := by simpa using h1
  have hm : (now[i], then_[i]) ∈ now.zip then_ := by
    have hz : i < (now.zip then_).length := by simp; omega
    have := List.getElem_mem hz
    simpa using this
  simpa using h.value hm

/-- **The wider rule.** A term that holds with the old values holds with the new ones. -/
theorem reuse_wide (hW : W.Good) {e A : Term} (free : NoLocals e)
    (h : Replaced W U n now then_) (known : Typed W U n [] (fill then_ 0 e) A) :
    Typed W U n [] (fill now 0 e) (ren (between (now.zip then_)) A) := by
  have := known.ren hW h.fits
  simp only [Statement.ren, ren_fill h.fits.closed, ren_noLocals free, h.values] at this
  exact this

/-- The same for two terms that were found equal. -/
theorem reuse_wide_equal (hW : W.Good) {e d : Term} (freeE : NoLocals e) (freeD : NoLocals d)
    (h : Replaced W U n now then_) (known : Equal W U n [] (fill then_ 0 e) (fill then_ 0 d)) :
    Equal W U n [] (fill now 0 e) (fill now 0 d) := by
  have := known.ren hW h.fits
  simp only [Statement.ren, ren_fill h.fits.closed, ren_noLocals freeE, ren_noLocals freeD, h.values] at this
  exact this

/-! ### The comparison as the checker makes it -/

/-- The numbers of the values. A value is only made after all that it consists of, so what it names
is no younger. A value without the open mark names no variable. -/
structure Store where
  num : Term → Nat
  isOpen : Term → Bool
  older : ∀ i T v, Names i T v → num (.loc i T) ≤ num v
  closed : ∀ i T v, isOpen v = false → ¬ Names i T v

/-- Equal, or two variables of one type. -/
def samePair : Term × Term → Bool
  | (a, b) => a == b || match a, b with
    | .loc _ T, .loc _ S => T == S
    | _, _ => false

/-- One variable for one variable. -/
def oneToOne (ps : List (Term × Term)) : Bool :=
  ps.all fun p => ps.all fun q => (p.1 == q.1) == (p.2 == q.2)

/-- The number of the oldest variable that is replaced or put in, if there is one. -/
def oldest (S : Store) : List (Term × Term) → Option Nat
  | [] => none
  | (a, b) :: ps =>
    if a = b then oldest S ps
    else match oldest S ps with
      | none => some (min (S.num a) (S.num b))
      | some o => some (min (min (S.num a) (S.num b)) o)

/-- Whether the variable is replaced or put in. -/
def isRenamed (ps : List (Term × Term)) (x : Term) : Bool :=
  ps.any fun p => p.1 != p.2 && (p.1 == x || p.2 == x)

/-- Whether one of the pending terms may name such a variable. Also true when the visits run out. -/
def mayName (S : Store) (ps : List (Term × Term)) (o : Nat) : Nat → List Term → Bool
  | _, [] => false
  | visits, v :: rest =>
    if S.num v < o || !S.isOpen v then mayName S ps o visits rest
    else match visits with
      | 0 => true
      | visits + 1 => match v with
        | .loc i T => isRenamed ps (.loc i T) || mayName S ps o visits (T :: rest)
        | .app f a => mayName S ps o visits (f :: a :: rest)
        | .lam A b => mayName S ps o visits (A :: b :: rest)
        | .pi A B => mayName S ps o visits (A :: B :: rest)
        | .letE A v b => mayName S ps o visits (A :: v :: b :: rest)
        | _ => true
termination_by visits pending => (visits, pending.length)

/-- Whether the known judgment answers for the new values. -/
def accepts (S : Store) (visits : Nat) (now then_ : List Term) : Bool :=
  let ps := now.zip then_
  now.length == then_.length && ps.all samePair && oneToOne ps &&
    match oldest S ps with
    | none => false
    | some o => ps.all (fun p => !S.isOpen (kept p.1) || S.num (kept p.1) < o)
        || !mayName S ps o visits (ps.map fun p => kept p.1)

/-- Whether the known type is taken over as it is. -/
def typeStays (S : Store) (now then_ : List Term) (A : Term) : Bool :=
  match oldest S (now.zip then_) with
  | none => false
  | some o => S.num A < o || !S.isOpen A

theorem oldest_le {S : Store} : ∀ {ps : List (Term × Term)} {o}, oldest S ps = some o →
    ∀ p ∈ ps, p.1 ≠ p.2 → o ≤ S.num p.1 ∧ o ≤ S.num p.2
  | [], _, h => by simp [oldest] at h
  | (a, b) :: ps, o, h => by
    intro p hp hne
    simp only [oldest] at h
    split at h
    · next heq =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd heq hne
      · exact oldest_le h p hp hne
    · cases hr : oldest S ps with
      | none =>
        simp only [hr, Option.some.injEq] at h
        rcases List.mem_cons.mp hp with rfl | hp
        · simp only; omega
        · exact absurd (none_same hr p hp) hne
      | some o' =>
        simp only [hr, Option.some.injEq] at h
        rcases List.mem_cons.mp hp with rfl | hp
        · simp only; omega
        · have := oldest_le hr p hp hne; omega
where
  none_same {S : Store} : ∀ {ps : List (Term × Term)}, oldest S ps = none → ∀ p ∈ ps, p.1 = p.2
    | [], _, _, hp => by simp at hp
    | (a, b) :: ps, h, p, hp => by
      simp only [oldest] at h
      split at h
      · next heq =>
        rcases List.mem_cons.mp hp with rfl | hp
        · exact heq
        · exact none_same h p hp
      · cases hr : oldest S ps <;> simp [hr] at h

/-- A walk that says no has met every variable that the pending terms name. -/
theorem mayName_sound {S : Store} {ps : List (Term × Term)} {o : Nat} (ho : oldest S ps = some o)
    {visits : Nat} {pending : List Term} (h : mayName S ps o visits pending = false) :
    ∀ v ∈ pending, ∀ q ∈ ps, q.1 ≠ q.2 → ∀ j T, q.2 = .loc j T → ¬ Names j T v := by
  fun_induction mayName S ps o visits pending with
  | case1 => simp
  | case2 visits v rest hskip ih =>
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hskip
      rcases hskip with hlt | hcl
      · have h1 := S.older j T _ hn
        have h2 := (oldest_le ho q hq hne).2
        rw [hT] at h2; omega
      · exact S.closed j T _ hcl hn
    · exact ih h w hw q hq hne j T hT hn
  | case3 => simp at h
  | case4 rest visits i T' hskip ih =>
    simp only [Bool.or_eq_false_iff] at h
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · have := h.1
        simp only [isRenamed, List.any_eq_false] at this
        have := this q hq
        simp only [hT, beq_self_eq_true, Bool.or_true, Bool.and_true, bne_iff_ne, ne_eq, Decidable.not_not] at this
        exact hne (this.trans hT.symm)
      · exact ih h.2 _ (by simp) q hq hne j T hT hn
    · exact ih h.2 w (by simp [hw]) q hq hne j T hT hn
  | case5 rest visits f a hskip ih =>
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases hn with hn | hn <;> exact ih h _ (by simp) q hq hne j T hT hn
    · exact ih h w (by simp [hw]) q hq hne j T hT hn
  | case6 rest visits f a hskip ih =>
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases hn with hn | hn <;> exact ih h _ (by simp) q hq hne j T hT hn
    · exact ih h w (by simp [hw]) q hq hne j T hT hn
  | case7 rest visits f a hskip ih =>
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases hn with hn | hn <;> exact ih h _ (by simp) q hq hne j T hT hn
    · exact ih h w (by simp [hw]) q hq hne j T hT hn
  | case8 rest visits f a b hskip ih =>
    intro w hw q hq hne j T hT hn
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases hn with hn | hn | hn <;> exact ih h _ (by simp) q hq hne j T hT hn
    · exact ih h w (by simp [hw]) q hq hne j T hT hn
  | case9 => simp at h

/-- What the comparison establishes. The variables that are put in are live: each has a type. -/
theorem accepts_replaced {S : Store} {visits : Nat} (h : accepts S visits now then_ = true)
    (live : ∀ i T, .loc i T ∈ now → ∃ l, Typed W U n [] T (.sort l)) : Replaced W U n now then_ := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hlen, hpair⟩, hone⟩, hapart⟩ := h
  have pair : ∀ p ∈ now.zip then_, p.1 = p.2 ∨ ∃ i j T, p.1 = .loc i T ∧ p.2 = .loc j T := by
    intro p hp
    have := List.all_eq_true.mp hpair p hp
    obtain ⟨a, b⟩ := p
    simp only [samePair, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact .inl h
    · split at h
      · next i T j S' => exact .inr ⟨i, j, T, rfl, by simp_all⟩
      · simp at h
  have same : ∀ p ∈ now.zip then_, kept p.2 = kept p.1 := by
    intro p hp
    rcases pair p hp with h | ⟨i, j, T, h1, h2⟩
    · rw [h]
    · rw [h1, h2]; rfl
  refine ⟨by simpa using hlen, ?_, ?_, ?_⟩
  · intro p hp
    rcases pair p hp with h | ⟨i, j, T, h1, h2⟩
    · exact .inl h
    · refine .inr ⟨j, T, h2, by rw [h1]; trivial, ?_⟩
      have hm := (List.of_mem_zip (show (p.1, p.2) ∈ now.zip then_ from hp)).1
      rw [h1] at hm
      obtain ⟨l, hl⟩ := live i T hm
      rw [h1]; exact .loc hl
  · intro p hp q hq heq
    have := List.all_eq_true.mp (List.all_eq_true.mp hone p hp) q hq
    simpa [heq] using this
  · intro p hp q hq hne j T hT hn
    rw [same p hp] at hn
    cases ho : oldest S (now.zip then_) with
    | none => simp [ho] at hapart
    | some o =>
      simp only [ho, Bool.or_eq_true, Bool.not_eq_true'] at hapart
      rcases hapart with hall | hwalk
      · have := List.all_eq_true.mp hall p hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        rcases this with hcl | hlt
        · exact S.closed j T _ hcl hn
        · have h1 := S.older j T _ hn
          have h2 := (oldest_le ho q hq hne).2
          rw [hT] at h2; omega
      · exact mayName_sound ho hwalk _ (List.mem_map.mpr ⟨p, hp, rfl⟩) q hq hne j T hT hn

theorem typeStays_self {S : Store} {A : Term} (h : typeStays S now then_ A = true) :
    ren (between (now.zip then_)) A = A := by
  refine ren_self fun i T hi hn => ?_
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨hm, hne⟩ := between_some ha
  unfold typeStays at h
  cases ho : oldest S (now.zip then_) with
  | none => simp [ho] at h
  | some o =>
    simp only [ho, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with hlt | hcl
    · have h1 := S.older i T _ hn
      have h2 := (oldest_le ho _ hm hne).2
      simp only at h2; omega
    · exact S.closed i T _ hcl hn

/-! ### What is taken over holds -/

/-- **Theorem C.** The known judgment was made with the parameters `U` and read constants before the
place `k` only. Now the parameters are `V` and the constants before `n` are visible.

The first five hypotheses are what the checker tests. The last three it relies on: the term names
no free variable, and the new values are values of the check that is going on.

The term has a type with the new values. If the type test says so, that type is the known one, which
is asked to write no undeclared parameter where only the term was asked for its levels. -/
theorem reuse_sound (S : Store) (hW : W.Good) {U V : Nat → Prop} {k n visits : Nat} {e A : Term}
    (known : Typed W U k [] (fill then_ 0 e) A)
    (visible : k ≤ n)
    (levels : (∀ u, U u → V u) ∨ LevelsIn V e)
    (hit : accepts S visits now then_ = true)
    (free : NoLocals e)
    (live : ∀ i T, .loc i T ∈ now → ∃ l, Typed W V n [] T (.sort l))
    (liveLevels : ∀ a ∈ now, LevelsIn V a) :
    ∃ B, Typed W V n [] (fill now 0 e) B ∧
      (typeStays S now then_ A = true → (∀ u, U u → V u) ∨ LevelsIn V A → B = A) := by
  have hR : Replaced W V n now then_ := accepts_replaced hit live
  by_cases hsub : ∀ u, U u → V u
  · exact ⟨_, reuse_wide hW free hR (known.mono hsub visible), fun ht _ => typeStays_self ht⟩
  · have hlev : LevelsIn V e := levels.resolve_left hsub
    let f : Nat → Level := fun u => open Classical in if V u then .param u else .zero
    have hf : ∀ u, (f u).Declared V := by
      intro u; simp only [f]; split <;> simp [Level.Declared, *]
    have hid : ∀ u, V u → f u = .param u := fun u hu => by simp [f, hu]
    have hthen : then_.map (instL f) = then_ := by
      conv => rhs; rw [← List.map_id then_]
      refine List.map_congr_left fun b hb => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hi' : i < now.length := by rw [hR.length]; exact hi
      have hm : (now[i], then_[i]) ∈ now.zip then_ := by
        have hz : i < (now.zip then_).length := by simp; omega
        have := List.getElem_mem hz
        simpa using this
      have hl := liveLevels now[i] (List.getElem_mem hi')
      refine instL_id hid _ ?_
      have hp := List.all_eq_true.mp (by simp only [accepts, Bool.and_eq_true] at hit; exact hit.1.1.2) _ hm
      generalize now[i] = a at hp hl
      generalize then_[i] = b at hp
      simp only [samePair, Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with rfl | hp
      · exact hl
      · split at hp
        · next i T j S' => simp only [beq_iff_eq] at hp; subst hp; exact hl
        · simp at hp
    have h := (known.mono (fun _ hu => hu) visible).instL hW hf
    simp only [Statement.instL, instL_fill, hthen, instL_id hid e hlev, List.map_nil] at h
    refine ⟨_, reuse_wide hW free hR h, fun ht hA => ?_⟩
    rw [instL_id hid A (hA.resolve_left hsub)]
    exact typeStays_self ht

def size : Term → Nat
  | .bvar _ => 1
  | .loc _ T => size T + 1
  | .sort _ => 1
  | .const _ _ => 1
  | .app f a => size f + size a + 1
  | .lam A b => size A + size b + 1
  | .pi A B => size A + size B + 1
  | .letE A v b => size A + size v + size b + 1

def hasLocal : Term → Bool
  | .bvar _ => false
  | .loc _ _ => true
  | .sort _ => false
  | .const _ _ => false
  | .app f a => hasLocal f || hasLocal a
  | .lam A b => hasLocal A || hasLocal b
  | .pi A B => hasLocal A || hasLocal B
  | .letE A v b => hasLocal A || hasLocal v || hasLocal b

/-- Numbers and marks as asked for do exist: the size of a term is such a number. -/
def Store.bySize : Store where
  num := size
  isOpen := hasLocal
  older := by
    intro i T v
    induction v with
    | loc j S ih =>
      rintro (⟨rfl, rfl⟩ | h)
      · exact Nat.le_refl _
      · have := ih h; simp only [size] at *; omega
    | app f a hf ha | lam f a hf ha | pi f a hf ha =>
      rintro (h | h)
      · have := hf h; simp only [size] at *; omega
      · have := ha h; simp only [size] at *; omega
    | letE f a b hf ha hb =>
      rintro (h | h | h)
      · have := hf h; simp only [size] at *; omega
      · have := ha h; simp only [size] at *; omega
      · have := hb h; simp only [size] at *; omega
    | _ => exact False.elim
  closed := by
    intro i T v
    induction v <;> simp_all [hasLocal, Names]

end Reuse
