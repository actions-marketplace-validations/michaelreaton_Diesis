-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Lines
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! A substitution of levels, one line after the other. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-- What the lines of this substitution are about. -/
structure WithLevels (nm : W → Name) (D : Declares) (m : M) (ks : List Name) (us : List Level) : Prop where
  names : ks = D.parameters (node m m._subject).First
  declared : (Allegro.constant m (node m m._subject).First).Kind ≠ 0#32
  constant : kind (node m m._subject) = 4#32
  levels : Lvs (table m) nm (node m m._subject).Second us
  length : us.length = ks.length
  rows : ∀ r : W, r.toNat < m._rowCount.toNat → r = 0#32 ∨ ∃ x, Is (table m) nm (row m r).Term x ∧ Is (table m) nm (row m r).Result (x.withLevels ks us)

theorem Good.levels (g : Good nm D env m) (s : m._session = 2#32) : ∃ ks us, WithLevels nm D m ks us := by
  cases g.rows with
  | none _ a => exact absurd s a
  | values a => rw [s] at a; exact absurd a (by decide)
  | levels _ k a b c d => exact ⟨_, _, rfl, k, a, b, c, d⟩

theorem levelFor_is (g : Good nm D env m) {ks : List Name} {us : List Level} (v : WithLevels nm D m ks us) (n : W) :
    (m.LevelFor n).ifReturns fun r => r = 0#32 ∨ Lv (table m) nm r (Level.subst.go ks us (nm n)) := by
  unfold Compiled.Diesis.Rules.Rules.LevelFor
  run g
  obtain ⟨ls, a, b⟩ := g.constants.parameters _ v.declared
  obtain ⟨_, a', _, c, small⟩ := g.isLevels a.kinds
  cases a.one a'
  rw [← v.names] at b
  have small' : (node m (constant m (node m m._subject).First).Levels).Third.toNat < 2 ^ 31 := by omega
  have distinct := g.constants.distinct _ v.declared
  rw [← v.names] at distinct
  refine loop_ifReturns (fun s => s.1.toNat ≤ (node m (constant m (node m m._subject).First).Levels).Third.toNat ∧ ∃ before ks' us', ks = before ++ ks' ∧ Lvs (table m) nm s.2.1 (ks'.map .param) ∧ Lvs (table m) nm s.2.2 us' ∧
    us'.length = ks'.length ∧ ks'.length + s.1.toNat = (node m (constant m (node m m._subject).First).Levels).Third.toNat ∧ ∀ p ∈ ks', Level.subst.go ks' us' p = Level.subst.go ks us p)
    ⟨by simp, [], ks, us, rfl, b ▸ a, v.levels, v.length, by rw [c, b]; simp, fun _ _ => rfl⟩ fun s h => ?_
  obtain ⟨h1, before, ks', us', split', l1, l2, h2, h3, h4⟩ := h
  unfold Compiled.Diesis.Rules.Rules.LevelFor.loop1
  split
  · rename_i lt
    obtain ⟨lt, up⟩ := next_nat small' h1 lt
    obtain ⟨p, ks'', rfl⟩ := List.exists_cons_of_length_pos (l := ks') (by omega)
    obtain ⟨u, us'', rfl⟩ := List.exists_cons_of_length_pos (l := us') (by omega)
    change (Outcome.bind (m.Term s.2.1) fun a => Outcome.bind (m.Term s.2.2) _).ifReturns _
    run g
    generalize hq : List.map Level.param (p :: ks'') = q at l1
    cases l1 with
    | nil => simp at hq
    | cons k1 e1 r1 => cases l2 with
      | cons k2 e2 r2 =>
        simp only [List.map_cons, List.cons.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        generalize hw : Level.param p = w at e1
        cases e1 with
        | param k3 =>
          simp only [Level.param.injEq] at hw
          simp only [table_node] at *
          split
          · rename_i e
            exact .inr (by rw [← e, ← hw, ← h4 p (by simp), Level.subst.go, ite_eq_left rfl]; exact e2)
          · have fresh : p ∉ ks'' := by
              rw [split'] at distinct
              exact (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
            refine ⟨by simp only [up]; omega, before ++ [p], ks'', us'', by rw [split']; simp, r1, r2, by simpa using h2, by simp only [up]; simp at h3; omega, fun q hq => ?_⟩
            rw [← h4 q (by simp [hq]), Level.subst.go, ite_eq_right (by rintro rfl; exact fresh hq)]
        | _ => simp at hw
  · exact .inl rfl

theorem levelPart_is (g : Good nm D env m) {ks : List Name} {us : List Level} (v : WithLevels nm D m ks us) (t r : W) :
    (m.LevelPart t r).ifReturns fun p => ∀ x, Is (table m) nm p x → ∀ y, Is (table m) nm t y → x = y.withLevels ks us := by
  have none : ∀ x, Is (table m) nm 0#32 x → False := fun x h => by
    cases x with
    | term => exact g.notZero h rfl
    | level => exact g.notZeroLevel h rfl
    | levels => have := h.kinds; simp only [table_node, g.first] at this; simp at this
  unfold Compiled.Diesis.Rules.Rules.LevelPart
  run g
  split
  · rename_i z
    exact fun x hx y hy => by rw [hx.one hy]; exact (g.isPlain hy z _ _).symm
  split
  · rename_i k
    refine Outcome.ifReturns_mono (levelFor_is g v _) fun p h x hx y hy => ?_
    rcases h with rfl | h
    · exact (none _ hx).elim
    · have e := Lv.param (nm := nm) (T := table m) k
      rw [Is.one (y := .level _) hx h, Is.one (y := .level _) hy e]; rfl
  split
  · split
    · rename_i lt _
      simp only [Outcome.value_ifReturns]
      split
      · rename_i h
        intro x hx y hy
        simp only [row_there] at h hx
        simp only [BitVec.ult, decide_eq_true_eq] at lt
        rcases v.rows r lt with z | ⟨w, a, b⟩
        · subst z; exact (none _ ((h.symm.trans g.firstRow) ▸ hy)).elim
        · subst h; rw [hy.one a]; exact hx.one b
      · exact fun x hx => (none _ hx).elim
    · trivial
  · exact fun x hx => (none _ hx).elim

/-! ### The thing of each kind with levels, if its parts are the parts with levels -/
section
variable {t r : W} {ks : List Name} {us : List Level}
/-- This part becomes that one. -/
def LevelPart (T : Table) (nm : W → Name) (ks : List Name) (us : List Level) (p q : W) : Prop := ∀ x, Is T nm q x → ∀ y, Is T nm p y → x = y.withLevels ks us

theorem LevelPart.term {p q : W} (h : LevelPart T nm ks us p q) {a b : Expr} (y : Ex T nm q b) (x : Ex T nm p a) : b = a.instantiateLevelParams ks us := by
  simpa [Thing.withLevels] using h (.term b) y (.term a) x
theorem LevelPart.level {p q : W} (h : LevelPart T nm ks us p q) {a b : Level} (y : Lv T nm q b) (x : Lv T nm p a) : b = a.subst ks us := by
  simpa [Thing.withLevels] using h (.level b) y (.level a) x
theorem LevelPart.levels {p q : W} (h : LevelPart T nm ks us p q) {a b : List Level} (y : Lvs T nm q b) (x : Lvs T nm p a) : b = a.map (Level.subst ks us) := by
  simpa [Thing.withLevels] using h (.levels b) y (.levels a) x

/-- Two things of the same kind with two parts. -/
theorem level_two {x y : Thing} (hx : Is T nm t x) (hy : Is T nm r y) (same : kind (T.node t) = kind (T.node r))
    (k : kind (T.node t) = 5#32 ∨ kind (T.node t) = 6#32 ∨ kind (T.node t) = 7#32 ∨ kind (T.node t) = 18#32 ∨ kind (T.node t) = 19#32 ∨ kind (T.node t) = 22#32)
    (h1 : LevelPart T nm ks us (T.node t).First (T.node r).First) (h2 : LevelPart T nm ks us (T.node t).Second (T.node r).Second) : ∃ x, Is T nm t x ∧ Is T nm r (x.withLevels ks us) := by
  refine ⟨x, hx, ?_⟩
  cases x with
  | term e => cases y with
    | term e' =>
      simp only [Is] at hx hy
      cases hx with
      | app q a b => cases hy with
        | app q' a' b' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h1.term a' a, ← h2.term b' b]; exact .app q' a' b'
        | _ => simp_all
      | lam q a b => cases hy with
        | lam q' a' b' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h1.term a' a, ← h2.term b' b]; exact .lam q' a' b'
        | _ => simp_all
      | pi q a b => cases hy with
        | pi q' a' b' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h1.term a' a, ← h2.term b' b]; exact .pi q' a' b'
        | _ => simp_all
      | _ => clear same; simp_all
    | level => have := Ex.kinds hx; have := Lv.kinds hy; rw [same] at *; omega
    | levels => have := Ex.kinds hx; rw [same] at this; rcases Lvs.kinds hy with h | h <;> rw [h] at this <;> simp at this
  | level l => cases y with
    | term => have := Ex.kinds hy; have := Lv.kinds hx; rw [same] at *; omega
    | level l' =>
      simp only [Is] at hx hy
      cases hx with
      | max q a b => cases hy with
        | max q' a' b' => simp only [Thing.withLevels, Is, Level.subst, ← h1.level a' a, ← h2.level b' b]; exact .max q' a' b'
        | _ => simp_all
      | imax q a b => cases hy with
        | imax q' a' b' => simp only [Thing.withLevels, Is, Level.subst, ← h1.level a' a, ← h2.level b' b]; exact .imax q' a' b'
        | _ => simp_all
      | _ => clear same; simp_all
    | levels => have := Lv.kinds hx; rw [same] at this; rcases Lvs.kinds hy with h | h <;> rw [h] at this <;> simp at this
  | levels ls => cases y with
    | term => have := Ex.kinds hy; rw [← same] at this; rcases Lvs.kinds hx with h | h <;> rw [h] at this <;> simp at this
    | level => have := Lv.kinds hy; rw [← same] at this; rcases Lvs.kinds hx with h | h <;> rw [h] at this <;> simp at this
    | levels ls' =>
      simp only [Is] at hx hy
      cases hx with
      | cons q a b => cases hy with
        | cons q' a' b' => simp only [Thing.withLevels, Is, List.map_cons, ← h1.level a' a, ← h2.levels b' b]; exact .cons q' a' b'
        | _ => simp_all
      | _ => clear same; simp_all
end
end Allegro
