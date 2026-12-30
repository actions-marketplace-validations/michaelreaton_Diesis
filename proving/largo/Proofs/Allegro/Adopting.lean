-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Keeping
import Allegro.Fitting
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-!
A declaration enters the environment in one of two ways. The interpreter has checked it alone, or it has checked it with answers to its questions about types, and facts of the rules say that these answers are right.
Then there is a judge of con-leche's rules that gives just these answers, and con-leche's own check says yes with it.
-/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit nameNumber ask after given checkPlain checkPlain_ok)
variable {E E' : Env} {j : M} {nm : W → Name} {m : M} {D : Declares} {env : Env}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### A judge that gives these answers -/

section
open Classical
variable (E) (e1 e2 : Expr) (l : Level) (e3 e4 : Expr)

/-- It answers what is asked in this environment and under no variables. -/
noncomputable def answering (h1 : Infer E .full 0 e1 e2) (h2 : Red E 0 e2 (.sort l)) (h3 : Infer E .full 0 e3 e4) (h4 : DefEq E 0 e4 e1) : Judge where
  whnf env d e := if env = E ∧ d = 0 then (if e = e2 then .ok (.sort l) else .error (.internal "this is not answered")) else .error (.internal "this is not answered")
  infer env d e := if env = E ∧ d = 0 then (given e1 e2 l e3 e4).inferType env d e else .error (.internal "this is not answered")
  equal env d a b := if env = E ∧ d = 0 then (given e1 e2 l e3 e4).isDefEq env d a b else .error (.internal "this is not answered")
  whnf_derived := by
    intro env d e e' h
    split at h
    · rename_i s; obtain ⟨rfl, rfl⟩ := s
      split at h
      · cases h; subst e; exact h2
      · cases h
    · cases h
  infer_derived := by
    intro env d e t h
    split at h
    · rename_i s; obtain ⟨rfl, rfl⟩ := s
      simp only [given] at h
      split at h
      · cases h; subst e; exact h1
      · split at h
        · cases h; subst e; exact h3
        · cases h
    · cases h
  equal_derived := by
    intro env d a b h
    split at h
    · rename_i s; obtain ⟨rfl, rfl⟩ := s
      simp only [given] at h
      split at h
      · split at h
        · subst a; subst b; exact h4
        · cases h
      · cases h
    · cases h
end

/-- The check of a plain declaration asks only in this environment and under no variables. -/
theorem checkPlain_same {a b : CheckerOps CheckM} (i : a.inferType E 0 = b.inferType E 0) (q : a.isDefEq E 0 = b.isDefEq E 0) (s : a.ensureSort E 0 = b.ensureSort E 0) (d : Declaration) : checkPlain a E d = checkPlain b E d := by
  cases d <;> simp only [checkPlain, checkConstantVal, checkDefnVal, checkThmVal, checkOpaqueVal, i, q, s]

theorem checkPlain_kind {a : CheckerOps CheckM} {d : Declaration} (h : checkPlain a E d = .ok E') : HasValue d := by
  unfold checkPlain at h
  split at h
  · cases h
  · cases d <;> first | trivial | cases h

/-- **Where the answers are derived by con-leche's rules, its check of the declaration says yes with a judge that gives them.** -/
theorem answered_by {lim : Nat} {pins : List NatOpPinSet} {e1 e2 : Expr} {l : Level} {e3 e4 : Expr} (h1 : Infer E .full 0 e1 e2) (h2 : Red E 0 e2 (.sort l)) (h3 : Infer E .full 0 e3 e4) (h4 : DefEq E 0 e4 e1) {d : Declaration}
    (ok : checkPlain (given e1 e2 l e3 e4) E d = .ok E') : HasValue d ∧ ∃ J, checkDecl (.verified lim) (Judged.ConLeche.pureOps J (.verified lim)) false pins E d = .ok E' := by
  refine ⟨checkPlain_kind ok, answering E e1 e2 l e3 e4 h1 h2 h3 h4, checkPlain_ok ?_⟩
  rw [← ok]
  refine checkPlain_same ?_ ?_ ?_ d
  · funext e; exact ite_eq_left ⟨rfl, rfl⟩
  · funext a b; exact ite_eq_left ⟨rfl, rfl⟩
  · funext e
    show Judged.ConLeche.ensureSortCore _ _ _ _ _ _ = _
    rw [Judged.ConLeche.ensureSortCore_eq]
    simp only [Judged.ConLeche.whnf, answering, and_self, ite_true, given]
    split <;> rfl

/-! ### The methods -/

theorem empty_run {lim : Nat} {pins : List NatOpPinSet} {ds : List Declaration} (h : MixedRun lim pins ds E) (none : ds = []) : E = Env.empty := by
  cases h with
  | nil => rfl
  | own => simp at none
  | answered => simp at none

theorem usePins_joined (h : Joined E j) (f : W) : (j.UsePins f).ifReturns fun r => Joined E r := by
  unfold Compiled.Diesis.Rules.Rules.UsePins
  refine after (Machine.usePins_is h.largo f) fun k ⟨good, grow, same, first, new, hi⟩ => ?_
  obtain ⟨pins, ds, run, _, none⟩ := h.run
  cases empty_run run (none first)
  have up : ∀ {i : W} {v : Machine.Val}, At (V j) i v → At k._runner._trees i v := fun a => a.grow grow
  have back : ∀ nm, Agrees { j with _largo := k } nm → Agrees j nm := fun nm => h.agreesBack grow
  refine ⟨good, by simp only [V, same]; exact up h.environment, ⟨new, [], .nil, fun _ => hi, fun _ => rfl⟩, h.someNames, h.roomNames, h.sizeNames, fun x z l => (h.named x z l).imp fun _ => up,
    h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, h.unread.imp id fun ⟨cs, a, b⟩ => ⟨cs, up a, b⟩, fun nm a => (h.good nm (back nm a)).sameCore rfl, fun nm a => (h.goodReleased nm (back nm a)).sameCore rfl, fun nm a x z => ?_, fun nm a c k => ?_⟩
  · obtain ⟨y, i, v⟩ := h.pairs nm (back nm a) x z
    exact ⟨y, i, up v⟩
  · obtain ⟨⟨ci, p, q⟩, r⟩ := h.shapes nm (back nm a) c k
    exact ⟨⟨ci, p, up q⟩, fun s => (r s).imp fun _ ⟨p, q⟩ => ⟨p, up q⟩⟩

/-- When the interpreter has taken a declaration, the facts are dropped, and all constants are to be looked at. -/
theorem taken_joined {α : Type} {claim : α → Prop} (h : Joined E j) {k : Compiled.Diesis.Largo.Machine} (good : Machine.Good k) (grow : Loop.Grows j._largo._runner._trees k._runner._trees) (there : At k._runner._trees k._environment (enc E'))
    (run : ∃ pins ds, MixedRun limit pins ds E' ∧ (k._pins ≠ 0#32 → At k._runner._trees k._pins (enc pins)) ∧ (k._pins = 0#32 → ds = [])) (more : Extends E E') (moreTables : KeepsTables E E') {f : M → Outcome α} (rest : ∀ r, Joined E' r → (f r).ifReturns claim) :
    ((Compiled.Diesis.Rules.Rules.Release { j with _largo := k }).bind fun r2 => (Compiled.Diesis.Largo.Machine.Environment r2._largo).bind fun r3 => (Compiled.Diesis.Largo.Machine.Branch r2._largo r3 0#32).bind fun r4 =>
      f { r2 with _unread := r4 }).ifReturns claim := by
  show ((Compiled.Diesis.Largo.Machine.Branch k k._environment 0#32).bind fun r4 => f { released { j with _largo := k } with _unread := r4 }).ifReturns claim
  refine after (Machine.branch_is good (place := 0#32) there (by inside)) fun u hu => rest _ ?_
  exact release_joined h good grow there run more moreTables (.inr ⟨E'.consts, hu, List.suffix_refl _⟩)

theorem declare_joined (h : Joined E j) (f : W) : (j.Declare f).ifReturns fun r => ∃ E', Joined E' r.2 ∧ Extends E E' := by
  unfold Compiled.Diesis.Rules.Rules.Declare
  obtain ⟨pins, ds, run, hp, none⟩ := h.run
  refine after (Machine.declare_is h.largo h.environment hp f) fun ⟨reason, k⟩ ⟨good, grow, first, same, new, not⟩ => ?_
  have first : k._pins ≠ 0#32 := by rw [same]; exact first
  have hp' : k._pins ≠ 0#32 → At k._runner._trees k._pins (enc pins) := fun q => by rw [same] at q ⊢; exact (hp q).grow grow
  refine ask (fun _ => ?_) fun no => ⟨E, h.step good ⟨grow, same, not no⟩, fun _ _ => id⟩
  rcases new with old | ⟨d, E', ok, hi⟩
  · exact taken_joined (claim := fun r : W × M => ∃ E', Joined E' r.2 ∧ Extends E E') (f := fun r => .value (0#32, r)) h good grow (by rw [old]; exact h.environment.grow grow) ⟨pins, ds, run, hp', fun q => absurd q first⟩ (fun _ _ => id) (fun _ _ => id) fun r hr => ⟨E, hr, fun _ _ => id⟩
  · exact taken_joined (claim := fun r : W × M => ∃ E', Joined E' r.2 ∧ Extends E E') (f := fun r => .value (0#32, r)) h good grow hi ⟨pins, _, .own run ok, hp', fun q => absurd q first⟩ (.own ok) (.own ok) fun r hr => ⟨E', hr, .own ok⟩

theorem says3_is (g : Good nm D env m) (f k l r : W) : m.Says3 f k l r = .value (decide (says (Allegro.fact m f) = k) && (decide ((Allegro.fact m f).Left = l) && decide ((Allegro.fact m f).Right = r))) := by
  unfold Compiled.Diesis.Rules.Rules.Says3
  rw [g.fact]; rfl

/-- A term of the table has no free variable if its number says so. -/
theorem no_free (g : Good nm D env m) {t : W} {e : Expr} (x : Ex (table m) nm t e) (z : (node m t).Fresh = 0#32) : WS 0 e := by
  obtain ⟨e', x', ok⟩ := g.isTerm (Ex.range x)
  cases Ex.one x x'
  exact (ok.fresh 0).mpr (by rw [z]; decide)

theorem ofSort {T : Table} {t : W} {e : Expr} (x : Ex T nm t e) (k : kind (T.node t) = 3#32) : ∃ l, e = .sort l ∧ Lv T nm (T.node t).First l := by
  cases x <;> simp_all

/-- What is found out about a node that stands for a closed expression is what con-leche asks of it. -/
theorem suits (g : Good nm D env m) {ps : List Name} {t : W} {e : Expr} (x : Ex (table m) nm t e) (z : loose (node m t) = 0#32) (f : Fits env (table m) nm ps t) : Machine.Suits env ps e := by
  obtain ⟨e', x', ok⟩ := g.isTerm (Ex.range x)
  cases Ex.one x x'
  obtain ⟨a, b, c⟩ := f.term _ x
  exact ⟨ok.loose 0 (by rw [z]; decide), a, b, c⟩

/-- The names of the level parameters are where `Adopt` looks for them. -/
theorem parameters_there {d : Declaration} {ps : List Name} {a b : Expr} (h : Machine.partsOf d = some (ps, a, b)) : 0 < (enc d).args.length ∧ 1 < ((enc d).part 0).args.length ∧ ((enc d).part 0).part 1 = enc ps := by
  cases d <;> cases h <;> exact ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.zero_lt_succ _), rfl⟩

theorem claims {ι α : Type} {x : Outcome α} {claim : ι → α → Prop} (h : ∀ i, x.ifReturns (claim i)) : x.ifReturns fun a => ∀ i, claim i a := by
  cases x <;> first | exact h | trivial
theorem itself {α : Type} (x : Outcome α) : x.ifReturns fun a => x = .value a := by cases x <;> trivial

theorem adopt_joined (h : Joined E j) (declaration hasType isSort valueHasType same type level value : W) (walk : Array Compiled.Diesis.Rules.Place) (count typeAt valueAt : W) :
    (j.Adopt declaration hasType isSort valueHasType same type level value walk count typeAt valueAt).ifReturns fun r => ∃ E', Joined E' r.2 ∧ Extends E E' := by
  obtain ⟨nm, ag⟩ := h.names
  have g := h.good nm ag
  have stay : ∃ E', Joined E' j ∧ Extends E E' := ⟨E, h, fun _ _ => id⟩
  unfold Compiled.Diesis.Rules.Rules.Adopt
  simp (zeta := false) only [pairAt_is h, Outcome.value_bind]
  extract_lets v1
  refine ask (fun _ => stay) (fun z => ?_)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at z
  obtain ⟨z1, z2, z3⟩ := z
  simp (zeta := false) only [g.term, g.fact, says3_is g, kind_is, says_is, loose_is, Outcome.value_bind]
  refine ask (fun f => ?_) (fun _ => stay)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨f1, f2, f3⟩ := f
  refine ask (fun f4 => ?_) (fun _ => stay)
  refine ask (fun c1 => ?_) (fun _ => stay)
  refine ask (fun c3 => ?_) (fun _ => stay)
  refine ask (fun t1 => ?_) (fun _ => stay)
  refine ask (fun t3 => ?_) (fun _ => stay)
  extract_lets next2
  rename_i next1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t1 t3
  obtain ⟨e1, e2, x1, x2, i1⟩ := g.ofTyped true (t1.1.trans rfl)
  obtain ⟨e3, e4, x3, x4, i3⟩ := g.ofTyped true (t3.1.trans rfl)
  rw [t1.2.1] at x1; rw [t3.2.1] at x3
  obtain ⟨p1, o1, a1⟩ := h.pairs nm ag _ z1
  obtain ⟨p2, o2, a2⟩ := h.pairs nm ag _ z2
  obtain ⟨p3, o3, a3⟩ := h.pairs nm ag _ z3
  cases Is.one o1 (show Is (table j) nm _ (.term e1) from x1)
  cases Is.one o3 (show Is (table j) nm _ (.term e3) from x3)
  have i1 := i1 0 (no_free g x1 f1)
  have i3 := i3 0 (no_free g x3 f3)
  suffices last : DefEq E 0 e4 e1 → next2.ifReturns fun r => ∃ E', Joined E' r.2 ∧ Extends E E' by
    refine ask (fun e => last ?_) (fun _ => ?_)
    · rw [e] at x1; cases Ex.one x1 x4; exact .refl
    refine ask (fun s => last ?_) (fun _ => stay)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    obtain ⟨a, b, xa, xb, q⟩ := g.ofEqual s.1
    rw [s.2.1] at xa; rw [s.2.2] at xb
    cases Ex.one xa x4; cases Ex.one xb x1
    exact q 0 (no_free g x4 f4) (no_free g x1 f1)
  intro d4
  -- the interpreter does the rest
  have go : ∀ l : Level, Lv (table j) nm (pair j level).Term l → Red E 0 e2 (.sort l) →
      next1.ifReturns fun r : Bool × M => ∃ E', Joined E' r.2 ∧ Extends E E' := by
    intro l xl r2
    cases Is.one o2 (show Is (table j) nm _ (.level l) from xl)
    obtain ⟨pins, ds, run, hp, _⟩ := h.run
    refine after (Machine.take_is h.largo declaration) fun _ ⟨eq, w, tv⟩ => ?_
    subst eq
    -- where the walk comes to the two terms, all that `Fit` says of its steps is said of them
    have at1 := fun ps => isAt_is (walk := walk) (before := count) (place := typeAt) (term := (pair j type).Term) (known := fun t => (∀ i : Nat, i < count.toNat → Fits E (table j) nm ps (walk.getD i noPlace).Term) → Fits E (table j) nm ps t) fun i l all => all i l
    have at3 := fun ps => isAt_is (walk := walk) (before := count) (place := valueAt) (term := (pair j value).Term) (known := fun t => (∀ i : Nat, i < count.toNat → Fits E (table j) nm ps (walk.getD i noPlace).Term) → Fits E (table j) nm ps t) fun i l all => all i l
    refine after (claims at1) fun b1 at1 => ?_
    refine ask (fun yes1 => ?_) (fun _ => stay)
    refine after (claims at3) fun b3 at3 => ?_
    refine ask (fun yes3 => ?_) (fun _ => stay)
    refine after (itself _) fun q hq => ?_
    refine after (itself _) fun q' hq' => ?_
    refine after (itself _) fun fit hfit => ?_
    refine ask (fun yes => ?_) (fun _ => stay)
    refine after (Machine.declareAnswered_is h.largo h.environment tv a1 a2 a3) fun ⟨yes, k⟩ ⟨good, grow, first, same, not, new⟩ => ?_
    have first : k._pins ≠ 0#32 := by rw [same]; exact first
    have hp' : k._pins ≠ 0#32 → At k._runner._trees k._pins (enc pins) := fun q => by rw [same] at q ⊢; exact (hp q).grow grow
    refine ask (fun yes => ?_) fun no => ⟨E, h.step good ⟨grow, same, not (by simpa using no)⟩, fun _ _ => id⟩
    obtain ⟨d, ps, E', rfl, parts, ok, hi⟩ := new yes
    obtain ⟨l0, l1, there⟩ := parameters_there parts
    have aq := branch0 h tv l0; rw [hq] at aq
    have aq' := branch1 h aq l1; rw [hq', there] at aq'
    have all := fit_is h ag walk count q' aq'; rw [hfit] at all
    have all := all ‹_›
    have ok := ok e2 e4 (suits g x1 c1 (at1 ps yes1 all)) (suits g x3 c3 (at3 ps yes3 all))
    obtain ⟨hv, J, ok⟩ := answered_by (lim := limit) (pins := pins) i1 r2 i3 d4 ok
    exact taken_joined (claim := fun r : Bool × M => ∃ E', Joined E' r.2 ∧ Extends E E') (f := fun r => .value (true, r)) h good grow hi ⟨pins, _, .answered J run hv ok, hp', fun q => absurd q first⟩ (.answered J ok) (.answered J ok) fun r hr => ⟨E', hr, .answered J ok⟩
  simp (zeta := false) only [next2]
  refine ask (fun s => ?_) (fun _ => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at s
    obtain ⟨l, rfl, xl⟩ := ofSort x2 s.1
    exact go l (s.2 ▸ xl) .refl
  refine ask (fun s => ?_) (fun _ => stay)
  refine ask (fun s' => ?_) (fun _ => stay)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s s'
  obtain ⟨a, b, xa, xb, q⟩ := g.ofReduces s.1
  rw [s.2] at xa
  cases Ex.one xa x2
  obtain ⟨l, rfl, xl⟩ := ofSort xb s'.1
  exact go l (s'.2 ▸ xl) (q 0 (no_free g x2 f2))
end Allegro
