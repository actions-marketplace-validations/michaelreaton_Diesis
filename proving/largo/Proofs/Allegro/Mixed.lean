-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Steps
import Functions

/-! Nothing is wrong with an environment that a mixed run has reached. -/

namespace Allegro
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
universe w

/-- A theorem, a definition or an opaque constant. -/
def HasValue : Declaration → Prop
  | .thmDecl .. | .defnDecl .. | .opaqueDecl .. => True
  | _ => False

/-- One declaration after the other, each checked by con-leche's own check, or, if it has a value, with answers that somebody else derives by con-leche's rules. No axioms but the ones that the check knows. -/
inductive MixedRun (lim : Nat) (pins : List NatOpPinSet) : List Declaration → Env → Prop
  | nil : MixedRun lim pins [] Env.empty
  | own {ds d E E'} : MixedRun lim pins ds E → checkDecl (.verified lim) (pureOps (.verified lim)) false pins E d = .ok E' → MixedRun lim pins (ds ++ [d]) E'
  | answered {ds d E E'} (J : Judge) : MixedRun lim pins ds E → HasValue d → checkDecl (.verified lim) (Judged.ConLeche.pureOps J (.verified lim)) false pins E d = .ok E' → MixedRun lim pins (ds ++ [d]) E'

variable {lim : Nat} {pins : List NatOpPinSet} {ds : List Declaration} {E E' : Env} {V : Type w} [SetTheory V]

theorem pushed_nodup {L : List ConstantInfo} {Q : List ProjTable} (h : (E.consts.map (·.name)).Nodup) (new : (L.map (·.name)).Nodup) (fresh : ∀ c ∈ L, E.find? c.name = none) :
    ((E.pushDelta L Q).consts.map (·.name)).Nodup := by
  simp only [Env.pushDelta, List.map_append, List.map_reverse, List.nodup_append, List.mem_reverse, List.mem_map]
  refine ⟨by simpa [List.Nodup, List.pairwise_reverse, ne_comm] using new, h, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  have := fresh a ha
  unfold Env.find? at this
  rw [List.find?_eq_none] at this
  exact this b hb (by simp [e])

/-- No two constants have the same name. -/
theorem MixedRun.nodup (h : MixedRun lim pins ds E) : (E.consts.map (·.name)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | own _ ok ih => rw [ConLeche.Cached.checkDecl_pushes ok]; exact pushed_nodup ih (ConLeche.Cached.checkDecl_fresh ok).1 (ConLeche.Cached.checkDecl_fresh ok).2
  | answered J _ _ ok ih => rw [Judged.ConLeche.Cached.checkDecl_pushes J ok]; exact pushed_nodup ih (Judged.ConLeche.Cached.checkDecl_fresh J ok).1 (Judged.ConLeche.Cached.checkDecl_fresh J ok).2

/-- A step keeps what was there. -/
def Extends (E E' : Env) : Prop := ∀ n c, E.find? n = some c → E'.find? n = some c
theorem Extends.own {d : Declaration} (ok : checkDecl (.verified lim) (pureOps (.verified lim)) false pins E d = .ok E') : Extends E E' := fun _ _ h => by
  rw [ConLeche.Cached.checkDecl_pushes ok]; exact find?_pushDelta_of_fresh (ConLeche.Cached.checkDecl_fresh ok).2 h
theorem Extends.answered {d : Declaration} (J : Judge) (ok : checkDecl (.verified lim) (Judged.ConLeche.pureOps J (.verified lim)) false pins E d = .ok E') : Extends E E' := fun _ _ h => by
  rw [Judged.ConLeche.Cached.checkDecl_pushes J ok]; exact find?_pushDelta_of_fresh (Judged.ConLeche.Cached.checkDecl_fresh J ok).2 h

/-- The projections that were there stay, too: a declaration brings some only for its own structures, whose names are new. -/
def KeepsTables (E E' : Env) : Prop := ∀ n t, E.findTable? n = some t → E'.findTable? n = some t
theorem tables_pushed {L : List ConstantInfo} {Q : List ProjTable} (own : ∀ t ∈ Q, ∃ c ∈ L, c.name = t.structName) (fresh : ∀ c ∈ L, E.find? c.name = none) : KeepsTables E (E.pushDelta L Q) := fun n t h => by
  obtain ⟨_, _, there⟩ := Env.findTable?_mem h
  obtain ⟨ci, hc⟩ := Option.isSome_iff_exists.mp there
  rw [Env.findTable?_of_isSome there] at h
  rw [Env.findTable?_of_isSome (by rw [find?_pushDelta_of_fresh fresh hc]; rfl)]
  unfold Env.pushDelta
  rw [List.find?_append, List.find?_eq_none.mpr fun q hq e => by
    obtain ⟨c, hc', same⟩ := own q (List.mem_reverse.mp hq)
    have := fresh c hc'
    rw [same, show q.structName = n by simpa using e, hc] at this; exact nomatch this]
  exact h
theorem own_tables {d : Declaration} : ∀ t ∈ declTables d, ∃ c ∈ declConstants d false, c.name = t.structName := fun t h => by
  obtain ⟨cv, caps, there, e⟩ := ConLeche.Cached.declTables_former h
  exact ⟨_, there, e⟩
theorem KeepsTables.own {d : Declaration} (ok : checkDecl (.verified lim) (pureOps (.verified lim)) false pins E d = .ok E') : KeepsTables E E' := by
  rw [ConLeche.Cached.checkDecl_pushes ok]; exact tables_pushed own_tables (ConLeche.Cached.checkDecl_fresh ok).2
theorem KeepsTables.answered {d : Declaration} (J : Judge) (ok : checkDecl (.verified lim) (Judged.ConLeche.pureOps J (.verified lim)) false pins E d = .ok E') : KeepsTables E E' := by
  rw [Judged.ConLeche.Cached.checkDecl_pushes J ok]; exact tables_pushed own_tables (Judged.ConLeche.Cached.checkDecl_fresh J ok).2

/-- A model of the environment grows with a declaration that has a value. This is con-leche's own step, with another judge. -/
theorem answered_step {d : Declaration} (J : Judge) {M : Name → List Nat → V} (h : FoldInv V E M) (kind : HasValue d)
    (ok : checkDecl (.verified lim) (Judged.ConLeche.pureOps J (.verified lim)) false pins E d = .ok E') : ∃ M' : Name → List Nat → V, FoldInv V E' M' := by
  obtain ⟨hPL, m, hcov, hN, hag⟩ := h
  have hrun := Judged.ConLeche.Semantics.checkDeclRun_of J (Ind := fun _ _ _ => True) (fun _ => trivial) ok
  have push := Judged.ConLeche.Cached.checkDecl_pushes J ok
  have fresh := (Judged.ConLeche.Cached.checkDecl_fresh J ok).2
  have new := Judged.ConLeche.Model.checkDecl_new J ok
  have hwf₂ : EnvWF E' := Judged.ConLeche.Semantics.declRun_envWF J (d := d) (allow := false) (lim := lim) m.wf (by
    refine ⟨hrun.1, ?_, hrun.2.2⟩
    cases d <;> first | exact hrun.2.1 | cases kind)
  have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
  have hoff := m.normalize_offBase
  have hag0 : AgreeOn E m.M m.normalize.M := m.normalize_agree
  have step : StepS V E m.normalize.M E' ∧ NatFacts E' := by
    obtain ⟨hnames, hrun, -⟩ := hrun
    cases d with
    | defnDecl cv value hint =>
      have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by simpa [ConLeche.basisNamesOk] using hnames
      have hR := hrun
      obtain ⟨type', value', -, -, rfl, -, -⟩ := hR
      exact ⟨Judged.ConLeche.Model.defnStep J _ hoff hcov₀ hrun hwf₂ hnres, (PlainStep.cons (c := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint) hnres).nat hN⟩
    | thmDecl cv value =>
      have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by simpa [ConLeche.basisNamesOk] using hnames
      have hR := hrun
      obtain ⟨-, type', value', -, -, -, rfl⟩ := hR
      exact ⟨Judged.ConLeche.Model.thmStep J _ hoff hcov₀ hrun hwf₂ hnres, (PlainStep.cons (c := .thmInfo ⟨cv.name, cv.levelParams, type'⟩) hnres).nat hN⟩
    | opaqueDecl cv value =>
      have hnres : ConLeche.reservedBasisNames.contains cv.name = false := by simpa [ConLeche.basisNamesOk] using hnames
      have hR := hrun
      obtain ⟨-, type', value', -, -, rfl, -⟩ := hR
      exact ⟨Judged.ConLeche.Model.opaqueStep J _ hoff hcov₀ hrun hwf₂ hnres, (PlainStep.cons (c := .axiomInfo ⟨cv.name, cv.levelParams, type'⟩) hnres).nat hN⟩
    | _ => cases kind
  obtain ⟨⟨m', hag', hcov', hnew⟩, hN'⟩ := step
  have hagM : AgreeOn E M m'.M := fun n hn => ((hag n hn).symm.trans (hag0 n hn)).trans (hag' n hn)
  refine ⟨m'.M, hPL.step m.wf (fun n ci hf => ?_) hagM hnew, m', hcov', hN', fun _ _ => rfl⟩
  exact Extends.answered J ok n ci hf

/-- There is a model of what a mixed run has reached. -/
theorem MixedRun.model (h : MixedRun lim pins ds E) : ∃ M : Name → List Nat → V, FoldInv V E M := by
  induction h with
  | nil => exact ⟨_, FoldInv.empty⟩
  | own _ ok ih => obtain ⟨_, i⟩ := ih; obtain ⟨_, _, i⟩ := i.step indTier ok nofun; exact ⟨_, i⟩
  | answered J _ k ok ih => obtain ⟨_, i⟩ := ih; exact answered_step J i k ok

/-- What it has reached has no constant that says that everything is true. -/
theorem MixedRun.nothing (V : Type w) [SetTheory V] (h : MixedRun lim pins ds E) : ∀ c ∈ E.consts, c.toConstantVal.type ≠ Machine.everything := by
  intro c there is
  obtain ⟨M, -, m, -⟩ := h.model (V := V)
  have inside := (m.const_ty c.name c (find?_self_of_nodup h.nodup there) (List.replicate c.toConstantVal.levelParams.length 0) (by simp)).2
  rw [is] at inside
  exact Machine.everything_empty inside

/-- It is an environment as con-leche wants it. -/
theorem MixedRun.wf (h : MixedRun lim pins ds E) : EnvWF E := by
  induction h with
  | nil => exact ConLeche.Semantics.EnvWF.empty
  | own _ ok ih => exact ConLeche.Semantics.declRun_envWF ih (ConLeche.Semantics.checkDeclRun_ofEnvFactsK ok)
  | @answered ds d E E' J _ kind ok ih =>
    have hrun := Judged.ConLeche.Semantics.checkDeclRun_of J (Ind := fun _ _ _ => True) (fun _ => trivial) ok
    refine Judged.ConLeche.Semantics.declRun_envWF J (d := d) (allow := false) (lim := lim) ih ⟨hrun.1, ?_, hrun.2.2⟩
    cases d <;> first | exact hrun.2.1 | cases kind

theorem MixedRun.find (h : MixedRun lim pins ds E) {c : ConstantInfo} (there : c ∈ E.consts) : E.find? c.name = some c := find?_self_of_nodup h.nodup there
end Allegro
#print axioms Allegro.MixedRun.nothing
