-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calculus

/-! Judgments survive when variables of the checker are replaced, when parameters are, and when
more constants or parameters are allowed. -/

namespace Reuse

open Term Statement

/-! ### Terms without loose variables, without checker variables, without foreign parameters -/

theorem up_below {n : Nat} : ∀ {t : Term} {k c : Nat}, Below k t → k ≤ c → up n c t = t := by
  intro t
  induction t <;> intro k c h hc <;> simp_all [up, Below]
  case bvar i => omega
  case app f a hf ha => exact ⟨hf h.1 hc, ha h.2 hc⟩
  case lam A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case pi A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case letE A v b hA hv hb => exact ⟨hA h.1 hc, hv h.2.1 hc, hb h.2.2 (by omega)⟩

theorem put_below {a : Term} : ∀ {t : Term} {k c : Nat}, Below k t → k ≤ c → put a c t = t := by
  intro t
  induction t <;> intro k c h hc <;> simp_all [put, Below]
  case bvar i => intro h'; omega
  case app f a hf ha => exact ⟨hf h.1 hc, ha h.2 hc⟩
  case lam A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case pi A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case letE A v b hA hv hb => exact ⟨hA h.1 hc, hv h.2.1 hc, hb h.2.2 (by omega)⟩

theorem fill_below {vs : List Term} : ∀ {t : Term} {k c : Nat}, Below k t → k ≤ c → fill vs c t = t := by
  intro t
  induction t <;> intro k c h hc <;> simp_all [fill, Below]
  case bvar i => intro h'; omega
  case app f a hf ha => exact ⟨hf h.1 hc, ha h.2 hc⟩
  case lam A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case pi A b hA hb => exact ⟨hA h.1 hc, hb h.2 (by omega)⟩
  case letE A v b hA hv hb => exact ⟨hA h.1 hc, hv h.2.1 hc, hb h.2.2 (by omega)⟩

theorem ren_noLocals {r} : ∀ {t : Term}, NoLocals t → ren r t = t := by
  intro t; induction t <;> simp_all [ren, NoLocals]

theorem instL_noLocals {f} : ∀ {t : Term}, NoLocals t → NoLocals (instL f t) := by
  intro t; induction t <;> simp_all [instL, NoLocals]

/-- A replacement does nothing to a term that names no replaced variable. -/
theorem ren_self {r} : ∀ {t : Term}, (∀ i T, (r i T).isSome → ¬ Names i T t) → ren r t = t := by
  intro t
  induction t with
  | loc i T ih =>
    intro h
    have hn : r i T = none := by
      cases hr : r i T with
      | none => rfl
      | some a => exact absurd (Or.inl ⟨rfl, rfl⟩) (h i T (by simp [hr]))
    simp only [ren, hn, Option.getD_none]
    rw [ih fun j S hj hS => h j S hj (Or.inr hS)]
  | _ => intro h; simp_all [ren, Names]

/-! ### Replacing variables commutes with the operations on terms -/

/-- What stands for a variable has no loose bound variable. -/
def ClosedR (r : Nat → Term → Option Term) : Prop := ∀ i T a, r i T = some a → Below 0 a

theorem ren_up {r} (hr : ClosedR r) (n : Nat) : ∀ (t : Term) (c : Nat), ren r (up n c t) = up n c (ren r t) := by
  intro t
  induction t <;> intro c <;> simp_all [ren, up]
  case bvar i => split <;> simp [ren]
  case loc i T hT =>
    cases h : r i T with
    | none => simp [up]
    | some a => simp [up_below (hr _ _ _ h) (Nat.zero_le c)]

theorem ren_put {r} (hr : ClosedR r) (a : Term) : ∀ (t : Term) (k : Nat),
    ren r (put a k t) = put (ren r a) k (ren r t) := by
  intro t
  induction t <;> intro k <;> simp_all [ren, put]
  case bvar i =>
    split
    · simp [ren]
    · split <;> simp [ren, ren_up hr]
  case loc i T hT =>
    cases h : r i T with
    | none => simp [put]
    | some a => simp [put_below (hr _ _ _ h) (Nat.zero_le k)]

theorem ren_fill {r} (hr : ClosedR r) (vs : List Term) : ∀ (t : Term) (k : Nat),
    ren r (fill vs k t) = fill (vs.map (ren r)) k (ren r t) := by
  intro t
  induction t <;> intro k <;> simp_all [ren, fill]
  case bvar i =>
    split
    · simp [ren]
    · cases vs[i - k]? <;> simp [ren]
  case loc i T hT =>
    cases h : r i T with
    | none => simp [fill]
    | some a => simp [fill_below (hr _ _ _ h) (Nat.zero_le k)]

/-! ### Replacing parameters commutes with the operations on terms -/

theorem instL_up (f : Nat → Level) (n : Nat) : ∀ (t : Term) (c : Nat), instL f (up n c t) = up n c (instL f t) := by
  intro t
  induction t <;> intro c <;> simp_all [instL, up]
  case bvar i => split <;> simp [instL]

theorem instL_put (f : Nat → Level) (a : Term) : ∀ (t : Term) (k : Nat),
    instL f (put a k t) = put (instL f a) k (instL f t) := by
  intro t
  induction t <;> intro k <;> simp_all [instL, put]
  case bvar i =>
    split
    · simp [instL]
    · split <;> simp [instL, instL_up]

theorem instL_fill (f : Nat → Level) (vs : List Term) : ∀ (t : Term) (k : Nat),
    instL f (fill vs k t) = fill (vs.map (instL f)) k (instL f t) := by
  intro t
  induction t <;> intro k <;> simp_all [instL, fill]
  case bvar i =>
    split
    · simp [instL]
    · cases vs[i - k]? <;> simp [instL]

theorem Level.subst_subst (f g : Nat → Level) : ∀ l : Level,
    (l.subst g).subst f = l.subst (fun u => (g u).subst f) := by
  intro l; induction l <;> simp_all [Level.subst]

theorem Level.eval_subst (f : Nat → Level) (v : Nat → Nat) : ∀ l : Level,
    (l.subst f).eval v = l.eval (fun u => (f u).eval v) := by
  intro l; induction l <;> simp_all [Level.subst, Level.eval]

theorem Level.subst_same {f : Nat → Level} {a b : Level} (h : a.Same b) : (a.subst f).Same (b.subst f) := by
  intro v; rw [eval_subst, eval_subst]; exact h _

theorem Level.subst_declared {f : Nat → Level} {U : Nat → Prop} (h : ∀ u, (f u).Declared U) :
    ∀ l : Level, (l.subst f).Declared U := by
  intro l; induction l <;> simp_all [Level.subst, Level.Declared]

theorem Level.subst_id {f : Nat → Level} {U : Nat → Prop} (h : ∀ u, U u → f u = .param u) :
    ∀ l : Level, l.Declared U → l.subst f = l := by
  intro l; induction l <;> simp_all [Level.subst, Level.Declared]

theorem Level.Declared.mono {U V : Nat → Prop} (h : ∀ u, U u → V u) : ∀ l : Level, l.Declared U → l.Declared V := by
  intro l; induction l <;> simp_all [Level.Declared]

theorem instL_instL (f g : Nat → Level) : ∀ t : Term,
    instL f (instL g t) = instL (fun u => (g u).subst f) t := by
  intro t; induction t <;> simp_all [instL, Level.subst_subst]

theorem instL_id {f : Nat → Level} {U : Nat → Prop} (h : ∀ u, U u → f u = .param u) :
    ∀ t : Term, LevelsIn U t → instL f t = t := by
  intro t
  induction t <;> simp_all [instL, LevelsIn]
  case sort l => exact Level.subst_id h l
  case const c ls =>
    intro hl
    conv => rhs; rw [← List.map_id ls]
    exact List.map_congr_left fun l hm => Level.subst_id h l (hl l hm)

theorem assign_subst (f : Nat → Level) : ∀ (ps : List Nat) (ls : List Level) (u : Nat),
    (assign ps ls u).subst f = assign ps (ls.map (·.subst f)) u
  | [], _, _ => by simp [assign, Level.subst]
  | _ :: _, [], _ => by simp [assign, Level.subst]
  | p :: ps, l :: ls, u => by
    simp only [assign, List.map_cons]
    split
    · rfl
    · exact assign_subst f ps ls u

/-! ### Judgments -/

/-- What every world here has to satisfy: a declaration names no checker variable, and a
computation rule does not look at which variable or parameter it meets. -/
structure World.Good (W : World) : Prop where
  type : ∀ c d, W.decl c = some d → NoLocals d.type
  value : ∀ c d v, W.decl c = some d → d.value = some v → NoLocals v
  step_ren : ∀ c t s r, ClosedR r → W.step c t s → W.step c (ren r t) (ren r s)
  step_instL : ∀ c t s f, W.step c t s → W.step c (instL f t) (instL f s)

/-- More constants and more parameters take no judgment away. -/
theorem Holds.mono {W : World} {U V : Nat → Prop} {n m : Nat} (hU : ∀ u, U u → V u) (hn : n ≤ m) {J : Statement}
    (h : Holds W U n J) : Holds W V m J := by
  induction h with
  | sort h => exact .sort (h.mono hU)
  | bvar h => exact .bvar h
  | loc _ ih => exact .loc ih
  | const hc hd hl hu => exact .const (by omega) hd hl fun l hm => (hu l hm).mono hU
  | app _ _ hf ha => exact .app hf ha
  | lam _ _ hA hb => exact .lam hA hb
  | pi _ _ hA hB => exact .pi hA hB
  | letE _ _ _ hA hv hb => exact .letE hA hv hb
  | conv _ _ _ ht hB he => exact .conv ht hB he
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans hw _ _ h1 h2 => exact .trans hw h1 h2
  | sorts h => exact .sorts h
  | consts h => exact .consts h
  | apps _ _ h1 h2 => exact .apps h1 h2
  | lams _ _ h1 h2 => exact .lams h1 h2
  | pis _ _ h1 h2 => exact .pis h1 h2
  | beta => exact .beta
  | zeta => exact .zeta
  | delta hc hd hv hl => exact .delta (by omega) hd hv hl
  | eta hw _ ih => exact .eta hw ih
  | irrel hw hz _ _ _ hP hp hq => exact .irrel hw hz hP hp hq
  | step hc hs => exact .step (by omega) hs

/-- The same statement with more bound variables around it. -/
def Statement.inside (Δ : List Term) : Statement → Statement
  | typed Γ t A => typed (Γ ++ Δ) t A
  | equal Γ t s => equal (Γ ++ Δ) t s

theorem Holds.inside {W : World} {U : Nat → Prop} {n : Nat} (Δ : List Term) {J : Statement} (h : Holds W U n J) :
    Holds W U n (J.inside Δ) := by
  induction h with
  | sort h => exact .sort h
  | bvar h =>
    refine .bvar ?_
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  | loc h _ => exact .loc h
  | const hc hd hl hu => exact .const hc hd hl hu
  | app _ _ hf ha => exact .app hf ha
  | lam _ _ hA hb => exact .lam hA hb
  | pi _ _ hA hB => exact .pi hA hB
  | letE _ _ _ hA hv hb => exact .letE hA hv hb
  | conv _ _ _ ht hB he => exact .conv ht hB he
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans hw _ _ h1 h2 => exact .trans hw h1 h2
  | sorts h => exact .sorts h
  | consts h => exact .consts h
  | apps _ _ h1 h2 => exact .apps h1 h2
  | lams _ _ h1 h2 => exact .lams h1 h2
  | pis _ _ h1 h2 => exact .pis h1 h2
  | beta => exact .beta
  | zeta => exact .zeta
  | delta hc hd hv hl => exact .delta hc hd hv hl
  | eta hw _ ih => exact .eta hw ih
  | irrel hw hz _ _ _ hP hp hq => exact .irrel hw hz hP hp hq
  | step hc hs => exact .step hc hs

def Statement.ren (r : Nat → Term → Option Term) : Statement → Statement
  | typed Γ t A => typed (Γ.map (Term.ren r)) (t.ren r) (A.ren r)
  | equal Γ t s => equal (Γ.map (Term.ren r)) (t.ren r) (s.ren r)

/-- Each variable that is replaced gets a closed term of the type it had. -/
structure Fits (W : World) (U : Nat → Prop) (n : Nat) (r : Nat → Term → Option Term) : Prop where
  closed : ClosedR r
  typed : ∀ i T a, r i T = some a → Typed W U n [] a (T.ren r)

/-- **Theorem A and B.** A judgment stays one when variables are replaced by terms of their type,
and an equal pair stays equal. The calculus has let, levels and constants from the start. -/
theorem Holds.ren {W : World} (hW : W.Good) {U : Nat → Prop} {n : Nat} {r} (hr : Fits W U n r) {J : Statement}
    (h : Holds W U n J) : Holds W U n (J.ren r) := by
  have fix : ∀ {c d ls}, W.decl c = some d →
      Term.ren r (instL (assign d.params ls) d.type) = instL (assign d.params ls) d.type :=
    fun hd => ren_noLocals (instL_noLocals (hW.type _ _ hd))
  induction h with
  | sort h => exact .sort h
  | bvar h =>
    simp only [Statement.ren, ren_up hr.closed, Term.ren]
    exact .bvar (by simp [h])
  | @loc Γ i T l _ ih =>
    simp only [Statement.ren, Term.ren]
    cases h : r i T with
    | none => exact .loc ih
    | some a => exact (hr.typed i T a h).inside (Γ.map (Term.ren r))
  | const hc hd hl hu =>
    simp only [Statement.ren, Term.ren, fix hd]
    exact .const hc hd hl hu
  | app _ _ hf ha =>
    simp only [Statement.ren, ren_put hr.closed]
    exact .app hf ha
  | lam _ _ hA hb => exact .lam hA hb
  | pi _ _ hA hB => exact .pi hA hB
  | letE _ _ _ hA hv hb =>
    simp only [Statement.ren, ren_put hr.closed] at hb
    exact .letE hA hv hb
  | conv _ _ _ ht hB he => exact .conv ht hB he
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans hw _ _ h1 h2 => exact .trans hw h1 h2
  | sorts h => exact .sorts h
  | consts h => exact .consts h
  | apps _ _ h1 h2 => exact .apps h1 h2
  | lams _ _ h1 h2 => exact .lams h1 h2
  | pis _ _ h1 h2 => exact .pis h1 h2
  | beta => simp only [Statement.ren, ren_put hr.closed]; exact .beta
  | zeta => simp only [Statement.ren, ren_put hr.closed]; exact .zeta
  | delta hc hd hv hl =>
    simp only [Statement.ren, ren_noLocals (instL_noLocals (hW.value _ _ _ hd hv))]
    exact .delta hc hd hv hl
  | eta hw _ ih =>
    simp only [Statement.ren, Term.ren, ren_up hr.closed]
    exact .eta hw ih
  | irrel hw hz _ _ _ hP hp hq => exact .irrel hw hz hP hp hq
  | step hc hs => exact .step hc (hW.step_ren _ _ _ _ hr.closed hs)

def Statement.instL (f : Nat → Level) : Statement → Statement
  | typed Γ t A => typed (Γ.map (Term.instL f)) (t.instL f) (A.instL f)
  | equal Γ t s => equal (Γ.map (Term.instL f)) (t.instL f) (s.instL f)

/-- A judgment stays one when its parameters are replaced by levels that are declared. -/
theorem Holds.instL {W : World} (hW : W.Good) {U V : Nat → Prop} {n : Nat} {f : Nat → Level}
    (hf : ∀ u, (f u).Declared V) {J : Statement} (h : Holds W U n J) : Holds W V n (J.instL f) := by
  have fix : ∀ (ps : List Nat) (ls : List Level) (t : Term),
      Term.instL f (Term.instL (assign ps ls) t) = Term.instL (assign ps (ls.map (·.subst f))) t := by
    intro ps ls t; rw [instL_instL]; congr 1; funext u; exact assign_subst f ps ls u
  induction h with
  | sort h => exact .sort (Level.subst_declared hf _)
  | bvar h =>
    simp only [Statement.instL, instL_up, Term.instL]
    exact .bvar (by simp [h])
  | loc _ ih => exact .loc ih
  | const hc hd hl hu =>
    simp only [Statement.instL, Term.instL, fix]
    refine .const hc hd (by simpa using hl) fun l hm => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    exact Level.subst_declared hf k
  | app _ _ hg ha =>
    simp only [Statement.instL, instL_put]
    exact .app hg ha
  | lam _ _ hA hb => exact .lam hA hb
  | pi _ _ hA hB => exact .pi hA hB
  | letE _ _ _ hA hv hb =>
    simp only [Statement.instL, instL_put] at hb
    exact .letE hA hv hb
  | conv _ _ _ ht hB he => exact .conv ht hB he
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans hw _ _ h1 h2 => exact .trans hw h1 h2
  | sorts h => exact .sorts (Level.subst_same h)
  | consts h =>
    refine .consts fun v => ?_
    have := h fun u => (f u).eval v
    simpa [Level.eval_subst, Function.comp_def] using this
  | apps _ _ h1 h2 => exact .apps h1 h2
  | lams _ _ h1 h2 => exact .lams h1 h2
  | pis _ _ h1 h2 => exact .pis h1 h2
  | beta => simp only [Statement.instL, instL_put]; exact .beta
  | zeta => simp only [Statement.instL, instL_put]; exact .zeta
  | delta hc hd hv hl =>
    simp only [Statement.instL, Term.instL, fix]
    exact .delta hc hd hv (by simpa using hl)
  | eta hw _ ih =>
    simp only [Statement.instL, Term.instL, instL_up]
    exact .eta hw ih
  | irrel hw hz _ _ _ hP hp hq => exact .irrel hw (Level.subst_same hz) hP hp hq
  | step hc hs => exact .step hc (hW.step_instL _ _ _ _ hs)

end Reuse
