-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Language

/-!
# What a program gives, without the count of nested calls
-/

namespace Machine

/-- Nobody answers questions. -/
def silent : Oracle := fun _ _ _ => False
/-- With these locals, the branches of `r`, the program `c` gives `v`. The functions are those of `P`. -/
def Gives (P : List Code) (r : Val) (c : Code) (v : Val) : Prop := ∃ n, Ev (fun i => P[i]?) silent n r.args c v

theorem Ev.more {T : Nat → Option Code} {O : Oracle} {n : Nat} {ρ : List Val} {c : Code} {v : Val} (h : Ev T O n ρ c v) : ∀ m, n ≤ m → Ev T O m ρ c v := by
  refine Ev.rec (motive_1 := fun n ρ c v _ => ∀ m, n ≤ m → Ev T O m ρ c v) (motive_2 := fun n ρ c v _ => ∀ m, n ≤ m → EvL T O m ρ c v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun e m _ => .var e
  · exact fun m _ => .quote
  · exact fun _ ih m l => .con (ih m l)
  · exact fun _ e _ ih1 ih2 m l => .case (ih1 m l) e (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .zero (ih1 m l) (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .succ (ih1 m l) (ih2 m l)
  · exact fun _ _ ih1 ih2 m l => .lete (ih1 m l) (ih2 m l)
  · intro n ρ f cs vs b v _ e _ ih1 ih2 m l
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .call (ih1 _ l) e (ih2 _ (by omega))
  · exact fun _ g ih m l => .prim (ih m l) g
  · exact fun _ g ih m l => .ask (ih m l) g
  · exact fun m _ => .nil
  · exact fun _ _ ih1 ih2 m l => .cons (ih1 m l) (ih2 m l)

section
variable {P : List Code} {r r' : Val}
theorem Gives.both {c d : Code} {v w : Val} (a : Gives P r c v) (b : Gives P r' d w) :
    ∃ n, Ev (fun i => P[i]?) silent n r.args c v ∧ Ev (fun i => P[i]?) silent n r'.args d w := by
  obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b
  exact ⟨max n m, a.more _ (Nat.le_max_left ..), b.more _ (Nat.le_max_right ..)⟩
theorem Gives.list {t : Nat} {cs : List Code} {w : Val} : Gives P r (.con t cs) w → ∃ vs, w = .con t vs := by
  rintro ⟨n, e⟩; cases e; exact ⟨_, rfl⟩
theorem Gives.local {i : Nat} {v : Val} (h : r.args[i]? = some v) : Gives P r (.var i) v := ⟨0, .var h⟩
theorem Gives.quote {v : Val} : Gives P r (.quote v) v := ⟨0, .quote⟩
theorem Gives.nothing : Gives P r (.con 0 []) (.con 0 []) := ⟨0, .con .nil⟩
theorem Gives.listed {c cs v vs} (a : Gives P r c v) (b : Gives P r (.con 0 cs) (.con 0 vs)) : Gives P r (.con 0 (c :: cs)) (.con 0 (v :: vs)) := by
  obtain ⟨n, a, b⟩ := a.both b
  cases b with | con b => exact ⟨n, .con (.cons a b)⟩
theorem Gives.build {t cs vs} (a : Gives P r (.con 0 cs) (.con 0 vs)) : Gives P r (.con t cs) (.con t vs) := by
  obtain ⟨n, a⟩ := a
  cases a with | con a => exact ⟨n, .con a⟩
theorem Gives.choose {c t vs alts b v} (a : Gives P r c (.con t vs)) (h : alts[t]? = some b) (g : Gives P r' b v) (e : r'.args = vs ++ r.args) : Gives P r (.case c alts) v := by
  obtain ⟨n, a, g⟩ := a.both g
  exact ⟨n, .case a h (e ▸ g)⟩
theorem Gives.zero {c z s v} (a : Gives P r c (.num 0)) (g : Gives P r z v) : Gives P r (.natCase c z s) v := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .zero a g⟩
theorem Gives.succ {c z s m v} (a : Gives P r c (.num (m + 1))) (g : Gives P r' s v) (e : r'.args = .num m :: r.args) : Gives P r (.natCase c z s) v := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .succ a (e ▸ g)⟩
theorem Gives.lete {c b v w} (a : Gives P r c v) (g : Gives P r' b w) (e : r'.args = v :: r.args) : Gives P r (.lete c b) w := by
  obtain ⟨n, a, g⟩ := a.both g; exact ⟨n, .lete a (e ▸ g)⟩
theorem Gives.call {f cs vs b v} (a : Gives P r (.con 0 cs) (.con 0 vs)) (h : P[f]? = some b) (g : Gives P (.con 0 vs) b v) : Gives P r (.call f cs) v := by
  obtain ⟨n, a, g⟩ := a.both g
  cases a.more (n + 1) (by omega) with | con a => exact ⟨n + 1, .call a h g⟩
theorem Gives.prim {p : Prim} {cs vs v} (a : Gives P r (.con 0 cs) (.con 0 vs)) (h : p.Gives vs v) : Gives P r (.prim p cs) v := by
  obtain ⟨n, a⟩ := a
  cases a with | con a => exact ⟨n, .prim a h⟩
end

/-- The number of an operation. -/
def primAt (n : Nat) : Option Prim :=
  [Prim.eq, .add, .sub, .mul, .div, .mod, .lt, .le, .max, .min, .pow, .gcd, .land, .lor, .xor, .shl, .shr, .log, .tag, .part, .asNumber, .find, .loose, .free, .param][n]?
end Machine
