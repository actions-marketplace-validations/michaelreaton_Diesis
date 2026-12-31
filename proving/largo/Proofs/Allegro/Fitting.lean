-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Learning
import CheckedFunctions
open Dotnet ConLeche ConLeche.Expr Depth

/-!
A walk through terms, their parts first, that looks at each once: whether it has no free variable, only these level parameters, and only constants that are declared.
-/

namespace Allegro
open Compiled.Diesis.Rules (Place)
open Machine (At enc after ask)
variable {E : Env} {j : M} {nm : W → Name} {T : Table} {ps : List Name}

def noPlace : Place := ⟨0#32, 0#32, 0#32, 0#32⟩

/-- What the walk finds out about an expression. -/
def Fine (E : Env) (ps : List Name) (e : Expr) : Prop := e.hasFvar = false ∧ e.allLevelParamsDefined ps = true ∧ e.constsResolve E = true

/-- And about a node, whatever it stands for. -/
structure Fits (E : Env) (T : Table) (nm : W → Name) (ps : List Name) (t : W) : Prop where
  term : ∀ e, Ex T nm t e → Fine E ps e
  level : ∀ l, Lv T nm t l → l.allParamsDefined ps = true
  levels : ∀ ls, Lvs T nm t ls → ls.all (Level.allParamsDefined ps) = true

/-! ### One step for each kind of node -/

theorem fits_two {t : W} (k : kind (T.node t) = 5#32 ∨ kind (T.node t) = 6#32 ∨ kind (T.node t) = 7#32 ∨ kind (T.node t) = 18#32 ∨ kind (T.node t) = 19#32 ∨ kind (T.node t) = 22#32)
    (a : Fits E T nm ps (T.node t).First) (b : Fits E T nm ps (T.node t).Second) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | app _ x y | lam _ x y | pi _ x y =>
      obtain ⟨a1, a2, a3⟩ := a.term _ x; obtain ⟨b1, b2, b3⟩ := b.term _ y
      simp [Fine, hasFvar, allLevelParamsDefined, constsResolve, a1, a2, a3, b1, b2, b3]
    | _ => simp_all
  · cases x with
    | max _ x y | imax _ x y => simp [Level.allParamsDefined, a.level _ x, b.level _ y]
    | _ => simp_all
  · cases x with
    | cons _ x y => simp [a.level _ x, b.levels _ y]
    | _ => simp_all

theorem fits_one {t : W} (k : kind (T.node t) = 3#32 ∨ kind (T.node t) = 17#32) (a : Fits E T nm ps (T.node t).First) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | sort _ x => simp [Fine, hasFvar, allLevelParamsDefined, constsResolve, a.level _ x]
    | _ => simp_all
  · cases x with
    | succ _ x => simp [Level.allParamsDefined, a.level _ x]
    | _ => simp_all
  · cases x <;> simp_all

theorem fits_none {t : W} (k : kind (T.node t) = 1#32 ∨ kind (T.node t) = 16#32 ∨ kind (T.node t) = 21#32) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | bvar _ => simp [Fine, hasFvar, allLevelParamsDefined, constsResolve]
    | _ => simp_all
  · cases x with
    | zero _ => simp [Level.allParamsDefined]
    | _ => simp_all
  · cases x with
    | nil _ => rfl
    | _ => simp_all

theorem fits_constant {t : W} (k : kind (T.node t) = 4#32) (there : (E.find? (nm (T.node t).First)).isSome = true) (a : Fits E T nm ps (T.node t).Second) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | const _ x => exact ⟨rfl, a.levels _ x, there⟩
    | _ => simp_all
  · cases x <;> simp_all
  · cases x <;> simp_all

theorem fits_parameter {t : W} (k : kind (T.node t) = 20#32) (there : nm (T.node t).First ∈ ps) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x <;> simp_all
  · cases x with
    | param _ => simpa [Level.allParamsDefined] using there
    | _ => simp_all
  · cases x <;> simp_all

theorem fits_let {t : W} (k : kind (T.node t) = 8#32) (a : Fits E T nm ps (T.node t).First) (b : Fits E T nm ps (T.node t).Second) (c : Fits E T nm ps (T.node t).Third) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | letE _ x y z =>
      obtain ⟨a1, a2, a3⟩ := a.term _ x; obtain ⟨b1, b2, b3⟩ := b.term _ y; obtain ⟨c1, c2, c3⟩ := c.term _ z
      simp [Fine, hasFvar, allLevelParamsDefined, constsResolve, a1, a2, a3, b1, b2, b3, c1, c2, c3]
    | _ => simp_all
  · cases x <;> simp_all
  · cases x <;> simp_all

theorem fits_projection {t : W} (k : kind (T.node t) = 11#32) (there : (E.find? (nm (T.node t).First)).isSome = true) (c : Fits E T nm ps (T.node t).Third) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · cases x with
    | proj _ x =>
      obtain ⟨c1, c2, c3⟩ := c.term _ x
      simp [Fine, hasFvar, allLevelParamsDefined, constsResolve, c1, c2, c3, there]
    | _ => simp_all
  · cases x <;> simp_all
  · cases x <;> simp_all

theorem fits_literal {t : W} (k : kind (T.node t) = 9#32 ∧ natLitStored E = true ∨ kind (T.node t) = 10#32 ∧ strLitStored E = true) : Fits E T nm ps t := by
  refine ⟨fun e x => ?_, fun l x => ?_, fun ls x => ?_⟩
  · rcases k with ⟨k, s⟩ | ⟨k, s⟩
    · cases x with
      | nat _ => exact ⟨rfl, rfl, s⟩
      | _ => simp_all
    · cases x with
      | text _ _ => exact ⟨rfl, rfl, s⟩
      | _ => simp_all
  · rcases k with ⟨k, _⟩ | ⟨k, _⟩ <;> cases x <;> simp_all
  · rcases k with ⟨k, _⟩ | ⟨k, _⟩ <;> cases x <;> simp_all

/-! ### The walk -/

theorem isIn (h : Joined E j) (name list : W) {n : Name} {ns : List Name} (hn : At (V j) name (enc n)) (hl : At (V j) list (enc ns)) : (j.IsNew name list).ifReturns fun r => r = false → n ∈ ns := by
  unfold Compiled.Diesis.Rules.Rules.IsNew
  refine loop_ifReturns (fun s => ∃ rest : List Name, At (V j) s (enc rest) ∧ (n ∈ rest → n ∈ ns)) ⟨ns, hl, id⟩ ?_
  rintro s ⟨rest, a, imp⟩
  unfold Compiled.Diesis.Rules.Rules.IsNew.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun _ => nofun) (fun z => ?_)
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons x xs =>
    refine after (branch0 h a (show 0 < 2 by decide)) fun q hq => ?_
    refine after (Machine.areSame_is h.largo hn hq) fun d hd => ?_
    refine ask (fun yes => fun _ => imp ?_) (fun _ => ?_)
    · rw [Machine.enc_inj.mp (hd.mp yes)]; exact List.mem_cons_self
    refine after (branch1 h a (show 1 < 2 by decide)) fun q' hq' => ?_
    exact ⟨xs, hq', fun there => imp (List.mem_cons_of_mem _ there)⟩

/-- A step that comes before this one, and what is known of the steps before this one. -/
theorem isAt_is {walk : Array Place} {before place term : W} {known : W → Prop} (all : ∀ i : Nat, i < before.toNat → known (walk.getD i noPlace).Term) :
    (Compiled.Diesis.Rules.Rules.IsAt walk before place term).ifReturns fun r => r = true → known term := by
  unfold Compiled.Diesis.Rules.Rules.IsAt
  refine ask (fun l => ?_) fun _ => nofun
  refine ask (fun _ => ?_) fun _ => trivial
  intro e
  have := all place.toNat (by simpa [BitVec.ult] using l)
  exact of_decide_eq_true e ▸ this

/-- What holds after a round, if `known` is what is found out about a term. -/
def Round (walk : Array Place) (count : W) (known : W → Prop) : Step W Bool → Prop
  | .next t => t.toNat ≤ count.toNat ∧ ∀ i : Nat, i < t.toNat → known (walk.getD i noPlace).Term
  | .done r => r = true → ∀ i : Nat, i < count.toNat → known (walk.getD i noPlace).Term

theorem fit_is (h : Joined E j) (ag : Agrees j nm) (walk : Array Place) (count levels : W) (hl : At (V j) levels (enc ps)) :
    (j.Fit walk count levels).ifReturns fun r => r = true → ∀ i : Nat, i < count.toNat → Fits E (table j) nm ps (walk.getD i noPlace).Term := by
  have g := h.good nm ag
  unfold Compiled.Diesis.Rules.Rules.Fit
  refine ask (fun _ => nofun) (fun pos => ?_)
  have rc := range32 count
  have pos : count.toNat < 2 ^ 31 := by
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero, Int.not_lt] at pos; omega
  refine loop_ifReturns (fun s => s.toNat ≤ count.toNat ∧ ∀ i : Nat, i < s.toNat → Fits E (table j) nm ps (walk.getD i noPlace).Term) ⟨Nat.zero_le _, fun i l => absurd l (Nat.not_lt_zero _)⟩ ?_
  rintro s ⟨le, all⟩
  have rs := range32 s
  refine Outcome.ifReturns_mono (claim := Round walk count (Fits E (table j) nm ps)) ?_ fun step r => by cases step <;> exact r
  unfold Compiled.Diesis.Rules.Rules.Fit.loop1
  refine ask (fun l => ?_) (fun l => fun _ => ?_)
  rotate_left
  · simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at l
    have e : s.toNat = count.toNat := by omega
    rw [← e]; exact all
  have l : s.toNat < count.toNat := by simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at l; omega
  refine ask (fun _ => ?_) (fun _ => trivial)
  extract_lets v1 v2
  change (Outcome.bind (Compiled.Diesis.Rules.Rules.Term j v2.Term) _).ifReturns _
  simp (zeta := false) only [g.term, kind_is, Outcome.value_bind]
  extract_lets
  rename_i next1 next2 _ _ _ _ _ _ _ next4 next7
  have good : Fits E (table j) nm ps v2.Term → next1.ifReturns (Round walk count (Fits E (table j) nm ps)) := fun fits => by
    have e : (s + 1#32).toNat = s.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    show (s + 1#32).toNat ≤ count.toNat ∧ ∀ i : Nat, i < (s + 1#32).toNat → _
    rw [e]
    refine ⟨by omega, fun i li => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp li with li | rfl
    · exact all i li
    · exact fits
  have good2 : ∀ a : Bool, (a = true → Fits E (table j) nm ps v2.Term) → (next2 a).ifReturns (Round walk count (Fits E (table j) nm ps)) := fun a fits =>
    ask (fun yes => good (fits yes)) (fun _ => nofun)
  have two : (kind (node j v2.Term) = 5#32 ∨ kind (node j v2.Term) = 6#32 ∨ kind (node j v2.Term) = 7#32 ∨ kind (node j v2.Term) = 18#32 ∨ kind (node j v2.Term) = 19#32 ∨ kind (node j v2.Term) = 22#32) →
      next4.ifReturns (Round walk count (Fits E (table j) nm ps)) := fun k => by
    refine after (isAt_is all) fun a ha => ?_
    refine ask (fun yes => ?_) (fun _ => good2 _ nofun)
    exact after (isAt_is all) fun b hb => good2 _ fun yes' => fits_two k (ha yes) (hb yes')
  have one : (kind (node j v2.Term) = 3#32 ∨ kind (node j v2.Term) = 17#32) →
      next7.ifReturns (Round walk count (Fits E (table j) nm ps)) := fun k =>
    after (isAt_is all) fun b hb => good2 _ fun yes => fits_one k (hb yes)
  have known : ∀ c : W, (constant j c).Kind ≠ 0#32 → (E.find? (nm c)).isSome = true := fun c k => by
    obtain ⟨ci, _, found, _⟩ := g.constants.type c k; rw [found]; rfl
  refine ask (fun k => two (.inl k)) (fun _ => ?_)
  refine ask (fun k => two (.inr (.inl k))) (fun _ => ?_)
  refine ask (fun k => two (.inr (.inr (.inl k)))) (fun _ => ?_)
  refine ask (fun k => two (.inr (.inr (.inr (.inl k))))) (fun _ => ?_)
  refine ask (fun k => two (.inr (.inr (.inr (.inr (.inl k)))))) (fun _ => ?_)
  refine ask (fun k => two (.inr (.inr (.inr (.inr (.inr k)))))) (fun _ => ?_)
  refine ask (fun k => ?_) (fun _ => ?_)
  · change (Outcome.bind (Compiled.Diesis.Rules.Rules.Constant j _) _).ifReturns _
    rw [g.constant]
    refine ask (fun _ => good2 _ nofun) (fun there => ?_)
    exact after (isAt_is all) fun b hb => good2 _ fun yes => fits_constant k (known _ there) (hb yes)
  refine ask (fun k => good (fits_none (.inl k))) (fun _ => ?_)
  refine ask (fun k => good (fits_none (.inr (.inl k)))) (fun _ => ?_)
  refine ask (fun k => good (fits_none (.inr (.inr k)))) (fun _ => ?_)
  refine ask (fun k => one (.inl k)) (fun _ => ?_)
  refine ask (fun k => one (.inr k)) (fun _ => ?_)
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine ask (fun p => ?_) (fun _ => good2 _ nofun)
    refine ask (fun _ => ?_) (fun _ => trivial)
    simp only [Bool.and_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at p
    have r1 := range32 (node j v2.Term).First; have r2 := range32 j._nameCount
    have rn := h.roomNames; have sn := h.sizeNames
    have nz : (node j v2.Term).First ≠ 0#32 := by intro z; rw [z] at p; simp at p
    have low : (node j v2.Term).First.toNat < j._nameCount.toNat := by omega
    refine after (show (Compiled.Diesis.Rules.Rules.IsNew j _ levels).ifReturns _ from isIn h _ levels (ag _ nz low) hl) fun b hb => good2 _ fun yes => fits_parameter k (hb (by simpa using yes))
  refine ask (fun k => ?_) (fun _ => ?_)
  · refine after (isAt_is all) fun a ha => ?_
    refine ask (fun yes => ?_) (fun _ => good2 _ nofun)
    refine after (isAt_is all) fun b hb => ?_
    refine ask (fun yes' => ?_) (fun _ => good2 _ nofun)
    exact after (isAt_is all) fun c hc => good2 _ fun yes'' => fits_let k (ha yes) (hb yes') (hc yes'')
  refine ask (fun k => ?_) (fun _ => ?_)
  · change (Outcome.bind (Compiled.Diesis.Rules.Rules.Constant j _) _).ifReturns _
    rw [g.constant]
    refine ask (fun _ => good2 _ nofun) (fun there => ?_)
    exact after (isAt_is all) fun b hb => good2 _ fun yes => fits_projection k (known _ there) (hb yes)
  refine ask (fun k => ?_) (fun _ => ?_)
  · exact good2 _ fun yes => fits_literal (.inl ⟨k, (g.names.type (by simpa using yes)).2⟩)
  · refine good2 _ fun yes => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at yes
    exact fits_literal (.inr ⟨yes.1, (g.names.text yes.2).2.1⟩)
end Allegro
