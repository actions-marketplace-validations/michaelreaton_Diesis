-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Comparing

/-! What `expr` and `into` accept gives what the program gives. -/
namespace Machine
variable {C : Nat → Option Nat} {K : List Val} {P : List Code}

/-- The local values of the program are where the spots say. -/
def EnvOk (l : List Val) (env : List Spot) (ρ : List Val) : Prop := ∀ (i : Nat) (s : Spot), env[i]? = some s → ∃ v, ρ[i]? = some v ∧ SpotOk l s v
theorem EnvOk.more {l e env ρ} (h : EnvOk l env ρ) : EnvOk (l ++ e) env ρ := fun i s g => (h i s g).imp fun _ k => ⟨k.1, k.2.more⟩
theorem EnvOk.cons {l env ρ s v} (h : EnvOk l env ρ) (k : SpotOk l s v) : EnvOk l (s :: env) (v :: ρ) := by
  intro i t g
  cases i with
  | zero => cases g; exact ⟨v, rfl, k⟩
  | succ i => exact h i t g

theorem newSpots_ok : ∀ (vs l : List Val) (env : List Spot) (ρ : List Val), EnvOk (l ++ vs) env ρ → EnvOk (l ++ vs) (newSpots l.length vs.length ++ env) (vs ++ ρ)
  | [], l, env, ρ, h => h
  | v :: vs, l, env, ρ, h => by
    have := newSpots_ok vs (l ++ [v]) env ρ (by simpa using h)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append] at this
    exact this.cons (by simp [SpotOk])

/-- How the end of a part is reached: with the value of the function, or at the next place with the value in the frame. -/
def Ends (C : Nat → Option Nat) (K : List Val) (P : List Code) (e : End) (l ρ : List Val) (c : Code) (w : Val) : Prop :=
  match e with
  | none => Gives P (.con 0 ρ) c w
  | some (h, to) => ∃ v, Gives P (.con 0 ρ) c v ∧ Rest C K (Does P) to (l.take h ++ [v]) w
def Fits (e : End) (top : Nat) : Prop := ∀ h to, e = some (h, to) → h ≤ top

def ExprOk (C : Nat → Option Nat) (K : List Val) (P : List Code) (n : Nat) : Prop := ∀ env c s sp r, expr K n env c s = some (sp, r) → Has C s.q s.ws → Has C r.q r.ws ∧
  ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ v e, (l ++ e).length = r.top ∧ Gives P (.con 0 ρ) c v ∧ SpotOk (l ++ e) sp v ∧ Rest C K (Does P) r.q (l ++ e) w
def ExprsOk (C : Nat → Option Nat) (K : List Val) (P : List Code) (n : Nat) : Prop := ∀ env cs s sps r, exprs K n env cs s = some (sps, r) → Has C s.q s.ws → Has C r.q r.ws ∧
  ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ vs e, (l ++ e).length = r.top ∧ Gives P (.con 0 ρ) (.con 0 cs) (.con 0 vs) ∧ SpotsOk (l ++ e) sps vs ∧ Rest C K (Does P) r.q (l ++ e) w
def IntoOk (C : Nat → Option Nat) (K : List Val) (P : List Code) (n : Nat) : Prop := ∀ e env c s r, into K n e env c s = some r → Has C s.q s.ws → Has C r.q r.ws ∧
  ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Fits e s.top → Rest C K (Does P) s.q l w → Ends C K P e l ρ c w
def AltsOk (C : Nat → Option Nat) (K : List Val) (P : List Code) (n : Nat) : Prop := ∀ e env cs ts s r, alts K n e env cs ts s = some r → Has C s.q s.ws → Has C r.q r.ws ∧
  ∀ (t : Nat) (c : Code) (to k : Nat), cs[t]? = some c → ts[t]? = some (to, k) → ∀ l vs ρ w, l.length = s.top → vs.length = k → EnvOk l env ρ → Fits e s.top → Rest C K (Does P) to (l ++ vs) w → Ends C K P e l (vs ++ ρ) c w

theorem Ends.less {e l l' ρ c w} (f : Fits e l.length) (h : Ends C K P e (l ++ l') ρ c w) : Ends C K P e l ρ c w := by
  cases e with
  | none => exact h
  | some p => simp only [Ends] at *; rwa [List.take_append_of_le_length (f _ _ rfl)] at h
/-- A program that gives what another one gives ends like it. -/
theorem Ends.of {e l ρ ρ' c d w} (h : Ends C K P e l ρ c w) (f : ∀ v, Gives P (.con 0 ρ) c v → Gives P (.con 0 ρ') d v) : Ends C K P e l ρ' d w := by
  cases e with
  | none => exact f _ h
  | some p => exact h.imp fun _ k => ⟨f _ k.1, k.2⟩

theorem finish_ok {e : End} {s : Spot} {ws : List Nat} {r : Nat × List Nat} {q : Nat} (h : finish K e s ws = some r) (hq : Has C q ws) :
    Has C (q + r.1) r.2 ∧ ∀ l ρ c v w, Gives P (.con 0 ρ) c v → SpotOk l s v → (∀ u, SpotOk l s u → u = v) → Rest C K (Does P) q l w → Ends C K P e l ρ c w := by
  cases e with
  | none =>
    simp only [finish, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨a, ⟨b, h1, h2⟩, rfl⟩ := h
    cases word_is h1
    obtain ⟨x, rfl, ok⟩ := spot_is h2
    refine ⟨hq.cons.2.cons.2, fun l ρ c v w g so un rest => ?_⟩
    have := ok _ _ (rest.of_ret hq.cons.1 hq.cons.2.cons.1)
    rw [Ends, un _ this]; exact g
  | some p =>
    obtain ⟨h', to⟩ := p
    simp only [finish, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨a, ⟨b, ⟨c, ⟨d, h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
    cases word_is h1; cases word_is h2
    obtain ⟨x, rfl, ok⟩ := spot_is h3
    cases word_is h4
    refine ⟨hq.cons.2.cons.2.cons.2.cons.2, fun l ρ c v w g so un rest => ?_⟩
    obtain ⟨u, o, r⟩ := rest.of_join hq.cons.1 hq.cons.2.cons.1 hq.cons.2.cons.2.cons.1 hq.cons.2.cons.2.cons.2.cons.1
    have := un _ (ok _ _ o)
    exact ⟨v, g, this ▸ r⟩
theorem SpotOk.one {l : List Val} {s : Spot} {v u : Val} (h : SpotOk l s v) (k : SpotOk l s u) : u = v := by
  cases s with
  | place x => simp only [SpotOk] at *; rw [h] at k; exact (Option.some.inj k).symm
  | is x => simp only [SpotOk] at *; rw [h, k]

theorem SpotsOk.one {l : List Val} {s : List Spot} {v u : List Val} (h : SpotsOk l s v) (k : SpotsOk l s u) : u = v := by
  induction h generalizing u with
  | nil => cases k; rfl
  | cons a _ ih => cases k with | cons b c => rw [a.one b, ih c]

theorem made_ok {op a : Nat} {ss : List Spot} {s : At'} {sp : Spot} {r : At'} (h : made K op a ss s = some (sp, r)) (hq : Has C s.q s.ws) :
    C s.q = some op ∧ C (s.q + 1) = some a ∧ C (s.q + 2) = some ss.length ∧ sp = .place s.top ∧ r.top = s.top + 1 ∧ r.q = s.q + 3 + ss.length ∧ Has C r.q r.ws ∧
      ∀ l vs, Opds C K l (s.q + 3) ss.length vs → SpotsOk l ss vs := by
  simp only [made, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨ws, ⟨b, ⟨c, ⟨d, h1, h2⟩, h3⟩, h4⟩, e⟩ := h
  cases e
  obtain ⟨top, q, ws', hs⟩ := s
  simp only at *
  cases word_is h1; cases word_is h2; cases word_is h3
  obtain ⟨g, ok⟩ := spots_is h4 hq.cons.2.cons.2.cons.2
  exact ⟨hq.cons.1, hq.cons.2.cons.1, hq.cons.2.cons.2.cons.1, trivial, trivial, trivial, g, ok⟩

/-- The value that an instruction puts on the frame. -/
theorem pushed {l e : List Val} {top : Nat} {v : Val} (h : (l ++ e).length = top) : (l ++ (e ++ [v])).length = top + 1 ∧ SpotOk (l ++ (e ++ [v])) (.place top) v := by
  subst h; constructor
  · simp; omega
  · simp only [SpotOk, ← List.append_assoc]; simp

theorem table_ok : ∀ {n : Nat} {ws r : List Nat} {ts : List (Nat × Nat)} {q : Nat}, table n ws = some (ts, r) → Has C q ws → Has C (q + 2 * n) r ∧ ts.length = n ∧
    ∀ (t to k : Nat), ts[t]? = some (to, k) → C (q + 2 * t) = some to ∧ C (q + 2 * t + 1) = some k
  | 0, ws, r, ts, q, h, hq => by simp only [table, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hq, rfl, by simp⟩
  | n + 1, [], _, _, _, h, _ | n + 1, [_], _, _, _, h, _ => by simp [table] at h
  | n + 1, a :: b :: ws, r, ts, q, h, hq => by
    simp only [table, Option.map_eq_some_iff] at h
    obtain ⟨⟨u, r'⟩, h, e⟩ := h
    cases e
    obtain ⟨g, len, ok⟩ := table_ok h hq.cons.2.cons.2
    refine ⟨by rwa [show q + 2 * (n + 1) = q + 1 + 1 + 2 * n by omega], by simp [len], fun t to k e => ?_⟩
    cases t with
    | zero => cases e; exact ⟨hq.cons.1, hq.cons.2.cons.1⟩
    | succ t => have := ok t to k e; rwa [show q + 2 * (t + 1) = q + 1 + 1 + 2 * t by omega]

section
variable {n : Nat} (stop : C 0 = some 13)

theorem exprs_step (he : ExprOk C K P n) (hes : ExprsOk C K P n) : ExprsOk C K P (n + 1) := by
  intro env cs s sps r h hq
  cases cs with
  | nil =>
    simp only [exprs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hq, fun l ρ w len _ rest => ⟨[], [], by simpa using len, ⟨0, .con .nil⟩, .nil, by simpa using rest⟩⟩
  | cons c cs =>
    simp only [exprs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨sp, u⟩, h1, ⟨sps', r'⟩, h2, e⟩ := h
    cases e
    obtain ⟨hu, ok1⟩ := he _ _ _ _ _ h1 hq
    obtain ⟨hr, ok2⟩ := hes _ _ _ _ _ h2 hu
    refine ⟨hr, fun l ρ w len env rest => ?_⟩
    obtain ⟨v, e, len1, g1, s1, rest1⟩ := ok1 l ρ w len env rest
    obtain ⟨vs, e', len2, g2, s2, rest2⟩ := ok2 (l ++ e) ρ w len1 env.more rest1
    exact ⟨v :: vs, e ++ e', by rw [← List.append_assoc]; exact len2, g1.listed g2, by rw [← List.append_assoc]; exact .cons s1.more s2, by rw [← List.append_assoc]; exact rest2⟩

/-- What an instruction with a list of values does. -/
theorem made_step {op a : Nat} {cs : List Code} {c : Code} {ss : List Spot} {env : List Spot} {s u : At'} {sp : Spot} {r : At'}
    (h : made K op a ss u = some (sp, r)) (hu : Has C u.q u.ws)
    (ok : ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ vs e, (l ++ e).length = u.top ∧ Gives P (.con 0 ρ) (.con 0 cs) (.con 0 vs) ∧ SpotsOk (l ++ e) ss vs ∧ Rest C K (Does P) u.q (l ++ e) w)
    (does : ∀ l w, C u.q = some op → C (u.q + 1) = some a → C (u.q + 2) = some ss.length → Rest C K (Does P) u.q l w →
      ∃ vs v, Opds C K l (u.q + 3) ss.length vs ∧ (∀ ρ, Gives P (.con 0 ρ) (.con 0 cs) (.con 0 vs) → Gives P (.con 0 ρ) c v) ∧ Rest C K (Does P) (u.q + 3 + ss.length) (l ++ [v]) w) :
    Has C r.q r.ws ∧ ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ v e, (l ++ e).length = r.top ∧ Gives P (.con 0 ρ) c v ∧ SpotOk (l ++ e) sp v ∧ Rest C K (Does P) r.q (l ++ e) w := by
  obtain ⟨c0, c1, c2, rfl, top, q, hr, args⟩ := made_ok h hu
  refine ⟨hr, fun l ρ w len env rest => ?_⟩
  obtain ⟨vs, e, len1, g, s1, rest1⟩ := ok l ρ w len env rest
  obtain ⟨vs', v, o, f, rest2⟩ := does _ _ c0 c1 c2 rest1
  cases s1.one (args _ _ o)
  exact ⟨v, e ++ [v], by rw [top]; exact (pushed len1).1, f _ g, (pushed len1).2, by rw [q, ← List.append_assoc]; exact rest2⟩

theorem expr_step (he : ExprOk C K P n) (hes : ExprsOk C K P n) (hi : IntoOk C K P n) : ExprOk C K P (n + 1) := by
  intro env c s sp r h hq
  have other : (match s.hints with
    | to :: hints => (into K n (some (s.top, to)) env c { s with hints }).bind fun r => if Nat.beq r.q to then some (.place s.top, { r with top := s.top + 1 }) else none
    | [] => none) = some (sp, r) → Has C r.q r.ws ∧
      ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ v e, (l ++ e).length = r.top ∧ Gives P (.con 0 ρ) c v ∧ SpotOk (l ++ e) sp v ∧ Rest C K (Does P) r.q (l ++ e) w := by
    intro h
    split at h
    · rename_i to hints _
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, h1, h2⟩ := h
      split at h2
      · rename_i e; cases h2
        have e := Nat.eq_of_beq_eq_true e
        obtain ⟨hr, ok⟩ := hi _ _ _ _ _ h1 hq
        refine ⟨hr, fun l ρ w len env rest => ?_⟩
        obtain ⟨v, g, rest'⟩ := ok l ρ w len env (by intro a b e; cases e; exact Nat.le_refl _) rest
        rw [← len, List.take_length] at rest'
        exact ⟨v, [v], by simp [len], g, by simp [SpotOk, ← len], by rw [e]; exact rest'⟩
      · cases h2
    · cases h
  cases c with
  | var i =>
    simp only [expr, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨sp', e, rfl, rfl⟩ := h
    refine ⟨hq, fun l ρ w len env rest => ?_⟩
    obtain ⟨v, a, b⟩ := env _ _ e
    exact ⟨v, [], by simpa using len, .local a, by simpa using b, by simpa using rest⟩
  | quote v =>
    simp only [expr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hq, fun l ρ w len _ rest => ⟨v, [], by simpa using len, .quote, rfl, by simpa using rest⟩⟩
  | con t cs =>
    simp only [expr, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ss, u⟩, h1, h2⟩ := h
    obtain ⟨hu, ok⟩ := hes _ _ _ _ _ h1 hq
    exact made_step h2 hu ok fun l w a b c rest => by
      obtain ⟨vs, o, r⟩ := rest.of_make a b c
      exact ⟨vs, _, o, fun _ g => g.build, r⟩
  | call f cs =>
    simp only [expr, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ss, u⟩, h1, h2⟩ := h
    obtain ⟨hu, ok⟩ := hes _ _ _ _ _ h1 hq
    exact made_step h2 hu ok fun l w a b c rest => by
      obtain ⟨vs, v, o, ⟨b, e, d⟩, r⟩ := rest.of_call a b c
      exact ⟨vs, v, o, fun _ g => g.call e d, r⟩
  | prim p cs =>
    simp only [expr, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ss, u⟩, h1, h2⟩ := h
    obtain ⟨hu, ok⟩ := hes _ _ _ _ _ h1 hq
    exact made_step h2 hu ok fun l w a b c rest => by
      obtain ⟨vs, v, o, d, r⟩ := rest.of_prim a b c
      exact ⟨vs, v, o, fun _ g => g.prim d, r⟩
  | lete c b =>
    simp only [expr, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, u⟩, h1, h2⟩ := h
    obtain ⟨hu, ok1⟩ := he _ _ _ _ _ h1 hq
    obtain ⟨hr, ok2⟩ := he _ _ _ _ _ h2 hu
    refine ⟨hr, fun l ρ w len env rest => ?_⟩
    obtain ⟨v, e, len1, g1, o1, rest1⟩ := ok1 l ρ w len env rest
    obtain ⟨x, e', len2, g2, o2, rest2⟩ := ok2 (l ++ e) (v :: ρ) w len1 (env.more.cons o1) rest1
    exact ⟨x, e ++ e', by rw [← List.append_assoc]; exact len2, g1.lete g2 rfl, by rw [← List.append_assoc]; exact o2, by rw [← List.append_assoc]; exact rest2⟩
  | stuck =>
    simp only [expr, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨ws, h1, rfl, rfl⟩ := h
    obtain ⟨top, q, ws', hs⟩ := s
    simp only at *
    cases word_is h1
    exact ⟨hq.cons.2, fun l ρ w _ _ rest => (rest.of_never hq.cons.1).elim⟩
  | case _ _ => exact other (by simp only [expr] at h; exact h)
  | natCase _ _ _ => exact other (by simp only [expr] at h; exact h)
  | ask _ _ => exact other (by simp only [expr] at h; exact h)

theorem alts_step (stop : C 0 = some 13) (hi : IntoOk C K P n) (ha : AltsOk C K P n) : AltsOk C K P (n + 1) := by
  intro e env cs ts s r h hq
  cases cs with
  | nil =>
    cases ts with
    | nil => simp only [alts, Option.some.injEq] at h; subst h; exact ⟨hq, by simp⟩
    | cons _ _ => simp [alts] at h
  | cons c cs =>
    cases ts with
    | nil => simp [alts] at h
    | cons t ts =>
      obtain ⟨to, k⟩ := t
      simp only [alts] at h
      split at h
      · rename_i z; cases Nat.eq_of_beq_eq_true z
        obtain ⟨hr, ok⟩ := ha _ _ _ _ _ _ h hq
        refine ⟨hr, fun t c' to k' a b l vs ρ w len lv env fit rest => ?_⟩
        cases t with
        | zero => cases b; exact (rest.of_never stop).elim
        | succ t => exact ok t c' to k' a b l vs ρ w len lv env fit rest
      · split at h
        · rename_i z; cases Nat.eq_of_beq_eq_true z
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨u, h1, h2⟩ := h
          obtain ⟨hu, ok1⟩ := hi _ _ _ _ _ h1 hq
          obtain ⟨hr, ok⟩ := ha _ _ _ _ _ _ h2 hu
          refine ⟨hr, fun t c' to k' a b l vs ρ w len lv env fit rest => ?_⟩
          cases t with
          | zero =>
            cases a; cases b; subst lv; rw [← len] at ok1 fit
            exact (ok1 (l ++ vs) (vs ++ ρ) w (by simp) (newSpots_ok _ _ _ _ env.more) (fun a b e => by have := fit a b e; simp; omega) rest).less fit
          | succ t => exact ok t c' to k' a b l vs ρ w len lv env fit rest
        · cases h

/-- A value that is there ends the part. -/
theorem finish_step {e : End} {env : List Spot} {c : Code} {s : At'} {sp : Spot} {u : At'} {w' : Nat × List Nat} (h : finish K e sp u.ws = some w')
    (hu : Has C u.q u.ws ∧ ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Rest C K (Does P) s.q l w → ∃ v e, (l ++ e).length = u.top ∧ Gives P (.con 0 ρ) c v ∧ SpotOk (l ++ e) sp v ∧ Rest C K (Does P) u.q (l ++ e) w) :
    Has C (u.q + w'.1) w'.2 ∧ ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Fits e s.top → Rest C K (Does P) s.q l w → Ends C K P e l ρ c w := by
  obtain ⟨hr, ok⟩ := finish_ok (P := P) h hu.1
  refine ⟨hr, fun l ρ w len env fit rest => ?_⟩
  obtain ⟨v, e', _, g, o, rest1⟩ := hu.2 l ρ w len env rest
  exact (ok _ ρ c v w g o (fun _ k => o.one k) rest1).less (len ▸ fit)

theorem test_is {c : Code} {cs : List Code} {o a b no yes} (h : testOf c cs = some (o, a, b, no, yes)) :
    ∃ p, c = .prim p [a, b] ∧ cs = [no, yes] ∧ (o = 10 ∧ p = .eq ∨ o = 11 ∧ p = .lt) := by
  unfold testOf at h
  split at h
  · cases h; exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · cases h; exact ⟨_, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · cases h

theorem exprs_length : ∀ (cs : List Code) (n : Nat) (env : List Spot) (s : At') (ss : List Spot) (r : At'), exprs K n env cs s = some (ss, r) → ss.length = cs.length
  | _, 0, _, _, _, _, h => by simp [exprs] at h
  | [], n + 1, _, _, _, _, h => by simp only [exprs, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | c :: cs, n + 1, _, _, _, _, h => by
    simp only [exprs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, ⟨_, _⟩, h, e⟩ := h
    cases e
    simp [exprs_length cs n _ _ _ _ h]

theorem into_step (he : ExprOk C K P n) (hes : ExprsOk C K P n) (hi : IntoOk C K P n) (ha : AltsOk C K P n) : IntoOk C K P (n + 1) := by
  intro e env c s r h hq
  have other : ((expr K n env c s).bind fun u => (finish K e u.1 u.2.ws).map fun w => { u.2 with q := u.2.q + w.1, ws := w.2 }) = some r → Has C r.q r.ws ∧
      ∀ l ρ w, l.length = s.top → EnvOk l env ρ → Fits e s.top → Rest C K (Does P) s.q l w → Ends C K P e l ρ c w := by
    intro h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨sp, u⟩, h1, w', h2, rfl⟩ := h
    exact finish_step h2 (he _ _ _ _ _ h1 hq)
  cases c with
  | lete c b =>
    simp only [into, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, u⟩, h1, h2⟩ := h
    obtain ⟨hu, ok1⟩ := he _ _ _ _ _ h1 hq
    obtain ⟨hr, ok2⟩ := hi _ _ _ _ _ h2 hu
    refine ⟨hr, fun l ρ w len env fit rest => ?_⟩
    obtain ⟨v, e', len1, g1, o1, rest1⟩ := ok1 l ρ w len env rest
    exact ((ok2 (l ++ e') (v :: ρ) w len1 (env.more.cons o1) (fun a b k => by have := fit a b k; simp at len1 ⊢; omega) rest1).less (len ▸ fit)).of fun x g => g1.lete g rfl
  | stuck =>
    simp only [into, Option.map_eq_some_iff] at h
    obtain ⟨ws, h1, rfl⟩ := h
    obtain ⟨top, q, ws', hs⟩ := s
    simp only at *
    cases word_is h1
    exact ⟨hq.cons.2, fun l ρ w _ _ _ rest => (rest.of_never hq.cons.1).elim⟩
  | natCase c z d =>
    simp only [into, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, u⟩, h1, ws, ⟨ws1, w1, w2⟩, h2⟩ := h
    obtain ⟨hu, ok1⟩ := he _ _ _ _ _ h1 hq
    obtain ⟨top, q, ws', hs⟩ := u
    simp only at *
    cases word_is w1
    obtain ⟨x, rfl, isx⟩ := spot_is w2
    split at h2
    · cases h2
    rename_i to ws
    simp only [Option.bind_eq_some_iff] at h2
    obtain ⟨u, h3, h4⟩ := h2
    obtain ⟨hu', ok2⟩ := hi _ _ _ _ _ h3 hu.cons.2.cons.2.cons.2
    split at h4
    case isFalse => cases h4
    rename_i z; have z := Nat.eq_of_beq_eq_true z
    simp only [Option.bind_eq_some_iff] at h4
    obtain ⟨ws2, ⟨ws3, w3, w4⟩, h5⟩ := h4
    obtain ⟨top', q', ws', hs'⟩ := u
    simp only at *
    cases word_is w3
    obtain ⟨y, rfl, isy⟩ := spot_is w4
    obtain ⟨hr, ok3⟩ := hi _ _ _ _ _ h5 hu'.cons.2.cons.2
    refine ⟨hr, fun l ρ w len env fit rest => ?_⟩
    obtain ⟨v, e', len1, g1, o1, rest1⟩ := ok1 l ρ w len env rest
    have fit' : Fits e top := fun a b k => by have := fit a b k; simp at len1; omega
    rcases rest1.of_if hu.cons.1 hu.cons.2.cons.1 hu.cons.2.cons.2.cons.1 with ⟨o, rest2⟩ | ⟨v', o, ne, rest2⟩
    · cases o1.one (isx _ _ o)
      exact ((ok2 (l ++ e') ρ w len1 env.more fit' rest2).less (len ▸ fit)).of fun x g => g1.zero g
    · cases o1.one (isx _ _ o)
      rw [← z] at rest2
      obtain ⟨m, o', rest3⟩ := rest2.of_before hu'.cons.1 hu'.cons.2.cons.1
      cases o1.one (isy _ _ o')
      have := pushed (v := .num m) len1
      rw [List.append_assoc] at rest3
      exact ((ok3 (l ++ (e' ++ [.num m])) (.num m :: ρ) w this.1 (env.more.cons this.2) (fun a b k => Nat.le_succ_of_le (fit' a b k)) rest3).less (len ▸ fit)).of fun x g => g1.succ g rfl
  | case c cs =>
    simp only [into] at h
    split at h
    · rename_i o a b no yes t
      obtain ⟨p, rfl, rfl, kind⟩ := test_is t
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨ss, u⟩, h1, ws, ⟨ws1, w1, w2⟩, h2⟩ := h
      obtain ⟨hu, ok1⟩ := hes _ _ _ _ _ h1 hq
      obtain ⟨top, q, ws', hs⟩ := u
      simp only at *
      cases word_is w1
      split at h2
      · cases h2
      rename_i to ws
      simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨u, h3, h4⟩ := h2
      split at h4
      case isFalse => cases h4
      rename_i z; have z := Nat.eq_of_beq_eq_true z
      have len2 : ss.length = 2 := exprs_length _ _ _ _ _ _ h1
      match ss, len2 with
      | [sa, sb], _ =>
      simp only [spots, Option.bind_eq_some_iff] at w2
      obtain ⟨ws2, w2, ws3, w3, w4⟩ := w2
      cases w4
      obtain ⟨x, rfl, isx⟩ := spot_is w2
      obtain ⟨y, rfl, isy⟩ := spot_is w3
      obtain ⟨hu', ok2⟩ := hi _ _ _ _ _ h3 hu.cons.2.cons.2.cons.2.cons.2
      obtain ⟨hr, ok3⟩ := hi _ _ _ _ _ h4 hu'
      refine ⟨hr, fun l ρ w len env fit rest => ?_⟩
      obtain ⟨vs, e', len1, g1, o1, rest1⟩ := ok1 l ρ w len env rest
      have fit' : Fits e top := fun a b k => by have := fit a b k; simp at len1; omega
      have two : ∃ v u t, Opd K (l ++ e') x v ∧ Opd K (l ++ e') y u ∧ p.Gives [v, u] (.bool t) ∧ Rest C K (Does P) (if t then q + 4 else to) (l ++ e') w := by
        rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact rest1.of_same hu.cons.1 hu.cons.2.cons.1 hu.cons.2.cons.2.cons.1 hu.cons.2.cons.2.cons.2.cons.1
        · exact rest1.of_less hu.cons.1 hu.cons.2.cons.1 hu.cons.2.cons.2.cons.1 hu.cons.2.cons.2.cons.2.cons.1
      obtain ⟨v, u', t, ox, oy, gives, rest2⟩ := two
      cases o1.one (.cons (isx _ _ ox) (.cons (isy _ _ oy) .nil))
      have g2 := g1.prim gives
      cases t with
      | true =>
        exact ((ok2 (l ++ e') ρ w len1 env.more fit' rest2).less (len ▸ fit)).of fun x g => g2.choose (vs := []) (t := 1) rfl g rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, ← z] at rest2
        exact ((ok3 (l ++ e') ρ w len1 env.more fit' rest2).less (len ▸ fit)).of fun x g => g2.choose (vs := []) (t := 0) rfl g rfl
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨s1, u⟩, h1, ws, ⟨ws1, ⟨ws2, w1, w2⟩, w3⟩, ⟨ts, ws3⟩, t1, h2⟩ := h
      obtain ⟨hu, ok1⟩ := he _ _ _ _ _ h1 hq
      obtain ⟨top, q, ws', hs⟩ := u
      simp only at *
      cases word_is w1
      obtain ⟨x, rfl, isx⟩ := spot_is w2
      cases word_is w3
      obtain ⟨ht, lent, entry⟩ := table_ok t1 hu.cons.2.cons.2.cons.2
      obtain ⟨hr, ok2⟩ := ha _ _ _ _ _ _ h2 ht
      refine ⟨hr, fun l ρ w len env fit rest => ?_⟩
      obtain ⟨v, e', len1, g1, o1, rest1⟩ := ok1 l ρ w len env rest
      have fit' : Fits e top := fun a b k => by have := fit a b k; simp at len1; omega
      obtain ⟨t, vs, to, ox, few, w4, w5, rest2⟩ := rest1.of_choose hu.cons.1 hu.cons.2.cons.1 hu.cons.2.cons.2.cons.1
      cases o1.one (isx _ _ ox)
      obtain ⟨⟨to', k⟩, e1⟩ : ∃ p, ts[t]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨e2, e3⟩ := entry _ _ _ e1
      rw [show q + 1 + 1 + 1 + 2 * t = q + 3 + 2 * t by omega, w4] at e2
      rw [show q + 1 + 1 + 1 + 2 * t + 1 = q + 4 + 2 * t by omega, w5] at e3
      cases e2; cases e3
      have e4 := List.getElem?_eq_getElem few
      exact ((ok2 t _ _ _ e4 e1 (l ++ e') vs ρ w len1 rfl env.more fit' rest2).less (len ▸ fit)).of fun x g => g1.choose e4 g rfl
  | call f cs =>
    cases e with
    | some p => exact other (by simp only [into] at h; exact h)
    | none =>
      simp only [into, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ss, u⟩, h1, h2⟩ := h
      obtain ⟨hu, ok⟩ := hes _ _ _ _ _ h1 hq
      split at h2
      · rename_i ws w0
        cases h2
        simp only [Option.bind_eq_some_iff] at w0
        obtain ⟨ws3, ⟨ws2, ⟨ws1, w1, w2⟩, w3⟩, w4⟩ := w0
        obtain ⟨top, q, ws', hs⟩ := u
        simp only at *
        cases word_is w1; cases word_is w2; cases word_is w3
        obtain ⟨hr, args⟩ := spots_is w4 hu.cons.2.cons.2.cons.2
        refine ⟨hr, fun l ρ w len env _ rest => ?_⟩
        obtain ⟨vs, e', len1, g1, o1, rest1⟩ := ok l ρ w len env rest
        obtain ⟨vs', o, b, e2, d⟩ := rest1.of_last hu.cons.1 hu.cons.2.cons.1 hu.cons.2.cons.2.cons.1
        cases o1.one (args _ _ o)
        exact g1.call e2 d
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h2
        obtain ⟨⟨sp, u'⟩, h3, w', h4, rfl⟩ := h2
        exact finish_step h4 (made_step h3 hu ok fun l w a b c rest => by
          obtain ⟨vs, v, o, ⟨b, e, d⟩, r⟩ := rest.of_call a b c
          exact ⟨vs, v, o, fun _ g => g.call e d, r⟩)
  | var _ | quote _ | con _ _ | prim _ _ | ask _ _ => exact other (by simp only [into] at h; exact h)

theorem all_ok (stop : C 0 = some 13) : ∀ n, ExprOk C K P n ∧ ExprsOk C K P n ∧ IntoOk C K P n ∧ AltsOk C K P n
  | 0 => ⟨fun _ _ _ _ _ h => by simp [expr] at h, fun _ _ _ _ _ h => by simp [exprs] at h, fun _ _ _ _ _ h => by simp [into] at h, fun _ _ _ _ _ _ h => by simp [alts] at h⟩
  | n + 1 =>
    have ⟨a, b, c, d⟩ := all_ok stop n
    ⟨expr_step a b c, exprs_step a b, into_step a b c d, alts_step stop c d⟩

/-- The numbers of a function give what the function gives. -/
theorem function_ok (stop : C 0 = some 13) {k q : Nat} {c : Code} {ws hints : List Nat} (h : function K k q c ws hints = true) (hq : Has C q ws)
    (vs : List Val) (few : vs.length = k) (w : Val) (rest : Rest C K (Does P) q vs w) : Gives P (.con 0 vs) c w := by
  unfold function at h
  split at h
  · rename_i r e
    subst few
    have env : EnvOk vs (newSpots 0 vs.length) vs := by
      have := newSpots_ok vs [] [] [] (by intro i s h; simp at h)
      simpa using this
    exact ((all_ok stop _).2.2.1 _ _ _ _ _ e hq).2 vs vs w rfl env (by intro a b e; cases e) rest
  · cases h
end
end Machine
#print axioms Machine.function_ok
