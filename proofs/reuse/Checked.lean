-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Renaming

/-! What a check of a term settles once for all that is evaluated from it: every constant in it is
visible and has as many levels as it declares, and every level names declared parameters only. -/

namespace Reuse

open Term Statement

/-- Every constant in the term is visible and has its number of levels. -/
def Counted (W : World) (n : Nat) : Term → Prop
  | .bvar _ => True
  | .loc _ T => Counted W n T
  | .sort _ => True
  | .const c ls => c < n ∧ ∃ d, W.decl c = some d ∧ ls.length = d.params.length
  | .app f a => Counted W n f ∧ Counted W n a
  | .lam A b => Counted W n A ∧ Counted W n b
  | .pi A B => Counted W n A ∧ Counted W n B
  | .letE A v b => Counted W n A ∧ Counted W n v ∧ Counted W n b

variable {W : World} {U : Nat → Prop} {n : Nat}

theorem Counted.mono {m : Nat} (h : n ≤ m) : ∀ {t : Term}, Counted W n t → Counted W m t := by
  intro t; induction t <;> simp_all [Counted]
  case const c ls => intro hc d hd hl; omega

theorem Counted.up {k : Nat} : ∀ {t : Term} {c : Nat}, Counted W n t → Counted W n (up k c t) := by
  intro t; induction t <;> intro c h <;> simp_all [Counted, Term.up]
  case bvar i => split <;> simp [Counted]

theorem Counted.instL {f : Nat → Level} : ∀ {t : Term}, Counted W n t → Counted W n (instL f t) := by
  intro t; induction t <;> simp_all [Counted, Term.instL]

theorem Counted.put {a : Term} (ha : Counted W n a) : ∀ {t : Term} {k : Nat}, Counted W n t → Counted W n (put a k t) := by
  intro t; induction t <;> intro k h <;> simp_all [Counted, Term.put]
  case bvar i =>
    split
    · simp [Counted]
    · split
      · exact ha.up
      · simp [Counted]

theorem Counted.of_put {a : Term} : ∀ {t : Term} {k : Nat}, Counted W n (Term.put a k t) → Counted W n t := by
  intro t
  induction t with
  | bvar i => intro _ _; trivial
  | loc i T _ => intro _ h; exact h
  | sort l => intro _ _; trivial
  | const c ls => intro _ h; exact h
  | app f a hf ha => intro _ h; exact ⟨hf h.1, ha h.2⟩
  | lam A b hA hb => intro _ h; exact ⟨hA h.1, hb h.2⟩
  | pi A B hA hB => intro _ h; exact ⟨hA h.1, hB h.2⟩
  | letE A v b hA hv hb => intro _ h; exact ⟨hA h.1, hv h.2.1, hb h.2.2⟩

theorem Counted.fill {vs : List Term} (hv : ∀ v ∈ vs, Counted W n v) : ∀ {t : Term} {k : Nat},
    Counted W n t → Counted W n (fill vs k t) := by
  intro t; induction t <;> intro k h <;> simp_all [Counted, Term.fill]
  case bvar i =>
    split
    · simp [Counted]
    · cases hx : vs[i - k]? with
      | none => simp [Counted]
      | some x => exact hv x (List.mem_of_getElem? hx)

theorem levels_of_put {a : Term} : ∀ {t : Term} {k : Nat}, LevelsIn U (Term.put a k t) → LevelsIn U t := by
  intro t
  induction t with
  | bvar i => intro _ _; trivial
  | loc i T _ => intro _ h; exact h
  | sort l => intro _ h; exact h
  | const c ls => intro _ h; exact h
  | app f a hf ha => intro _ h; exact ⟨hf h.1, ha h.2⟩
  | lam A b hA hb => intro _ h; exact ⟨hA h.1, hb h.2⟩
  | pi A B hA hB => intro _ h; exact ⟨hA h.1, hB h.2⟩
  | letE A v b hA hv hb => intro _ h; exact ⟨hA h.1, hv h.2.1, hb h.2.2⟩

/-- **A checked term names declared parameters only.** So a kept judgment may be used under another list
of parameters only if the list has every parameter written in the term: without one of them the term has
no type at all. -/
theorem typed_levels {Γ : List Term} {t A : Term} (h : Typed W U n Γ t A) : LevelsIn U t := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ t A = J at h
  induction h generalizing Γ t A <;> cases hJ
  case sort hl => exact hl
  case bvar => trivial
  case loc ih => have h := ih rfl; exact h
  case const hu => exact hu
  case app hf ha => exact ⟨hf rfl, ha rfl⟩
  case lam hA hb => exact ⟨hA rfl, hb rfl⟩
  case pi hA hB => exact ⟨hA rfl, hB rfl⟩
  case letE hA hv hb => exact ⟨hA rfl, hv rfl, levels_of_put (hb rfl)⟩
  case conv ht _ _ => exact ht rfl

/-- **The other half: under a list that has them all, the judgment stands.** The parameters that are not in
the list are replaced by zero, which changes nothing that is written here. -/
theorem typed_declared (hW : W.Good) {V : Nat → Prop} {Γ : List Term} {t A : Term} (h : Typed W U n Γ t A)
    (hΓ : ∀ B ∈ Γ, LevelsIn V B) (ht : LevelsIn V t) (hA : LevelsIn V A) : Typed W V n Γ t A := by
  classical
  let f : Nat → Level := fun u => if V u then .param u else .zero
  have hid : ∀ u, V u → f u = .param u := fun u hu => by simp [f, hu]
  have hf : ∀ u, (f u).Declared V := fun u => by
    by_cases hu : V u
    · simp [f, hu, Level.Declared]
    · simp [f, hu, Level.Declared]
  have hm : Γ.map (Term.instL f) = Γ := by
    conv => rhs; rw [← List.map_id Γ]
    exact List.map_congr_left fun B hB => instL_id hid B (hΓ B hB)
  have hj := h.instL hW hf
  simp only [Statement.instL, hm, instL_id hid t ht, instL_id hid A hA] at hj
  exact hj

/-- **The test for parameters is exact.** Where the context and the type name parameters of the list only, a
judgment made under another list holds under this one if and only if the term does so as well. -/
theorem levels_exact (hW : W.Good) {V : Nat → Prop} {Γ : List Term} {t A : Term} (h : Typed W U n Γ t A)
    (hΓ : ∀ B ∈ Γ, LevelsIn V B) (hA : LevelsIn V A) : Typed W V n Γ t A ↔ LevelsIn V t :=
  ⟨typed_levels, fun ht => typed_declared hW h hΓ ht hA⟩

/-- **Checked before evaluated, first half.** Where a term has a type, the count of levels is right
at every constant in it. -/
theorem typed_counted {Γ : List Term} {t A : Term} (h : Typed W U n Γ t A) : Counted W n t := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ t A = J at h
  induction h generalizing Γ t A <;> cases hJ
  case sort => trivial
  case bvar => trivial
  case loc ih => have h := ih rfl; exact h
  case const hc hd hl _ => exact ⟨hc, _, hd, hl⟩
  case app hf ha => exact ⟨hf rfl, ha rfl⟩
  case lam hA hb => exact ⟨hA rfl, hb rfl⟩
  case pi hA hB => exact ⟨hA rfl, hB rfl⟩
  case letE hA hv hb => exact ⟨hA rfl, hv rfl, (hb rfl).of_put⟩
  case conv ht _ _ => exact ht rfl

/-- Every declaration was checked with the constants before its own place, and a computation rule of a
constant makes no constant with a wrong count. -/
structure World.Checked (W : World) : Prop where
  type : ∀ c d, W.decl c = some d → ∃ V l, Typed W V c [] d.type (.sort l)
  value : ∀ c d v, W.decl c = some d → d.value = some v → ∃ V A, Typed W V c [] v A
  step : ∀ c m t s, c < m → W.step c t s → Counted W m t → Counted W m s

/-- What evaluation does, at any place in a term. -/
inductive Evaluates (W : World) (n : Nat) : Term → Term → Prop where
  | beta {A b a} : Evaluates W n (.app (.lam A b) a) (put a 0 b)
  | zeta {A v b} : Evaluates W n (.letE A v b) (put v 0 b)
  | delta {c d v ls} : c < n → W.decl c = some d → d.value = some v →
      Evaluates W n (.const c ls) (v.instL (assign d.params ls))
  | step {c t s} : c < n → W.step c t s → Evaluates W n t s
  | fn {f g a} : Evaluates W n f g → Evaluates W n (.app f a) (.app g a)
  | arg {f a b} : Evaluates W n a b → Evaluates W n (.app f a) (.app f b)
  | lamDomain {A B b} : Evaluates W n A B → Evaluates W n (.lam A b) (.lam B b)
  | lamBody {A b c} : Evaluates W n b c → Evaluates W n (.lam A b) (.lam A c)
  | piDomain {A B C} : Evaluates W n A B → Evaluates W n (.pi A C) (.pi B C)
  | piBody {A B C} : Evaluates W n B C → Evaluates W n (.pi A B) (.pi A C)
  | refl {t} : Evaluates W n t t
  | trans {t s r} : Evaluates W n t s → Evaluates W n s r → Evaluates W n t r

/-- **Second half.** Evaluation makes no wrong count from right ones. `delta` has no test of the number
of levels here, so this is what lets a checker leave that test out. -/
theorem Counted.evaluates (hW : W.Checked) {t s : Term} (h : Evaluates W n t s) : Counted W n t → Counted W n s := by
  induction h with
  | beta => intro h; exact h.2.put h.1.2
  | zeta => intro h; exact h.2.1.put h.2.2
  | delta hc hd hv =>
    intro _
    obtain ⟨_, _, ht⟩ := hW.value _ _ _ hd hv
    exact ((typed_counted ht).mono (by omega)).instL
  | step hc hs => exact hW.step _ _ _ _ hc hs
  | fn _ ih => intro h; exact ⟨ih h.1, h.2⟩
  | arg _ ih => intro h; exact ⟨h.1, ih h.2⟩
  | lamDomain _ ih => intro h; exact ⟨ih h.1, h.2⟩
  | lamBody _ ih => intro h; exact ⟨h.1, ih h.2⟩
  | piDomain _ ih => intro h; exact ⟨ih h.1, h.2⟩
  | piBody _ ih => intro h; exact ⟨h.1, ih h.2⟩
  | refl => exact id
  | trans _ _ h1 h2 => exact h2 ∘ h1

/-- The type that a checked term gets has right counts too, so it may be evaluated as well. -/
theorem type_counted (hW : W.Checked) {Γ : List Term} {t A : Term} (h : Typed W U n Γ t A)
    (hΓ : ∀ B ∈ Γ, Counted W n B) : Counted W n A := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ t A = J at h
  induction h generalizing Γ t A <;> cases hJ
  case sort => trivial
  case bvar h => exact (hΓ _ (List.mem_of_getElem? h)).up
  case loc h _ => exact typed_counted h
  case const hc hd _ _ =>
    obtain ⟨_, _, ht⟩ := hW.type _ _ hd
    exact ((typed_counted ht).mono (by omega)).instL
  case app hf ha => rename_i h1 h2; exact (typed_counted h2).put (hf hΓ rfl).2
  case lam hA _ _ hb =>
    refine ⟨typed_counted hA, hb (fun B hB => ?_) rfl⟩
    rcases List.mem_cons.mp hB with rfl | hB
    · exact typed_counted hA
    · exact hΓ B hB
  case pi => trivial
  case letE hb => exact hb hΓ rfl
  case conv hB _ _ _ _ => exact typed_counted hB

/-- The constant stands in the term with these levels, or in the type of a variable in it. -/
def Uses (c : Nat) (ls : List Level) : Term → Prop
  | .bvar _ => False
  | .loc _ T => Uses c ls T
  | .sort _ => False
  | .const k ks => k = c ∧ ks = ls
  | .app f a => Uses c ls f ∨ Uses c ls a
  | .lam A b => Uses c ls A ∨ Uses c ls b
  | .pi A B => Uses c ls A ∨ Uses c ls B
  | .letE A v b => Uses c ls A ∨ Uses c ls v ∨ Uses c ls b

theorem Counted.uses {c : Nat} {ls : List Level} : ∀ {t : Term}, Counted W n t → Uses c ls t →
    ∃ d, W.decl c = some d ∧ ls.length = d.params.length := by
  intro t
  induction t with
  | bvar | sort => intro _ h; exact h.elim
  | loc i T ih => exact ih
  | const k ks => rintro h ⟨rfl, rfl⟩; exact h.2
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    rintro h (hu | hu)
    · exact hf h.1 hu
    · exact ha h.2 hu
  | letE A v b hA hv hb =>
    rintro h (hu | hu | hu)
    · exact hA h.1 hu
    · exact hv h.2.1 hu
    · exact hb h.2.2 hu

/-- **The test is idle.** Whatever is evaluated from a checked term, every constant met has as many levels
as it declares. -/
theorem count_idle (hW : W.Checked) {t A s : Term} {c : Nat} {ls : List Level} {d : Decl}
    (checked : Typed W U n [] t A) (met : Evaluates W n t s) (hd : W.decl c = some d) (used : Uses c ls s) :
    ls.length = d.params.length := by
  obtain ⟨d', hd', hl⟩ := ((typed_counted checked).evaluates hW met).uses used
  rw [hd] at hd'; cases hd'; exact hl

/-- Not so for a term that nobody checked. -/
theorem unchecked_counts : ∃ (W : World) (t : Term), W.Checked ∧ ¬ Counted W 1 t :=
  ⟨{ decl := fun c => if c = 0 then some ⟨[0], .sort .zero, none⟩ else none, step := fun _ _ _ => False,
     trans := true, eta := true, irrel := true }, .const 0 [],
    ⟨fun c d h => ⟨fun _ => True, _, by
        have : d = ⟨[0], .sort .zero, none⟩ := by by_cases hc : c = 0 <;> simp_all
        subst this; exact .sort trivial⟩,
      fun c d v h hv => by by_cases hc : c = 0 <;> simp_all <;> (subst h; cases hv),
      fun _ _ _ _ _ h => h.elim⟩,
    fun h => by obtain ⟨_, d, hd, hl⟩ := h; simp at hd; subst hd; simp at hl⟩

end Reuse
