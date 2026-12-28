-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Consistency

/-!
What an `Acceptance` says: every one of its declarations is stored, with the name, the universe parameters and the type that it has, and a definition with its value.
-/
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)
namespace Machine
open ConLeche (Env Declaration ConstantInfo ConstantVal NatOpPinSet PureRun)

/-- The environment has what the declaration says. `sorryAx` is the one exception: con-leche accepts its declaration and stores nothing. -/
def Stored (E : Env) : Declaration → Prop
  | .axiomDecl val => val.name = ConLeche.sorryAxName ∨ ∃ c ∈ E.consts, c.toConstantVal = val
  | .defnDecl val value _ => ∃ hint, ConstantInfo.defnInfo val value hint ∈ E.consts
  | .thmDecl val _ => ∃ c ∈ E.consts, c.toConstantVal = val
  | .opaqueDecl val _ => ∃ c ∈ E.consts, c.toConstantVal = val
  | .indDecl block _ => ∀ b ∈ block, ∃ c ∈ E.consts, c.toConstantVal = b.toConstantVal
  | .quotDecl _ val => ∃ c ∈ E.consts, c.toConstantVal = val

theorem storesConstant_is {E : Env} {val : ConstantVal} (h : storesConstant E val = true) : ∃ c ∈ E.consts, c.toConstantVal = val := by
  unfold storesConstant at h
  split at h
  · rename_i c e; exact ⟨c, List.mem_of_find?_eq_some e, of_decide_eq_true h⟩
  · cases h
theorem storesConstants_is {E : Env} : ∀ {block : List ConstantInfo}, storesConstants E block = true → ∀ b ∈ block, ∃ c ∈ E.consts, c.toConstantVal = b.toConstantVal
  | [], _, _, there => nomatch there
  | c :: cs, h, b, there => by
    simp only [storesConstants, Bool.and_eq_true] at h
    rcases List.mem_cons.mp there with rfl | there
    · exact storesConstant_is h.1
    · exact storesConstants_is h.2 b there
theorem stores_is {E : Env} {d : Declaration} (h : stores E d = true) : Stored E d := by
  cases d with
  | axiomDecl val =>
    simp only [stores, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.imp id storesConstant_is
  | defnDecl val value hint =>
    simp only [stores, storesDefinition] at h
    split at h
    · rename_i val' value' hint' e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hint', List.mem_of_find?_eq_some e⟩
    · cases h
  | thmDecl val value => exact storesConstant_is h
  | opaqueDecl val value => exact storesConstant_is h
  | indDecl block n => exact storesConstants_is h
  | quotDecl kind val => exact storesConstant_is h

variable {P : List Code} {m : Mach}

theorem gives_checkStored (hP : (fun i => P[i]?) = program) {env : Env} {tree v : Val} {t : Nat}
    (g : Gives P (.con t [enc env, tree]) code_2 v) : v = enc (checkStored env tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_2 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n env tree v g

/-- An array in .NET has fewer than 2^31 places. -/
theorem requireStored_is (good : Good P m) (hP : (fun i => P[i]?) = program) {E : Env} (env : At m._values._nodes m._environment (enc E))
    (declarations facts : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (m.RequireStored declarations facts).ifReturns fun _ => ∀ i < declarations.size, ∃ d : Declaration, At m._values._nodes (declarations.getD i 0#32) (enc d) ∧ Stored E d := by
  unfold Compiled.Diesis.Largo.Machine.RequireStored
  refine loop_ifReturns (fun i => i.toNat ≤ declarations.size ∧ ∀ j < i.toNat, ∃ d : Declaration, At m._values._nodes (declarations.getD j 0#32) (enc d) ∧ Stored E d) (by simp) ?_
  rintro i ⟨le, before⟩
  unfold Compiled.Diesis.Largo.Machine.RequireStored.loop1
  have size : (BitVec.ofNat 32 declarations.size).toNat = declarations.size := by simp; omega
  have less : i.slt (BitVec.ofNat 32 declarations.size) = decide (i.toNat < declarations.size) := by
    rw [BitVec.slt_eq_ult_of_msb_eq (by rw [BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2 * i.toNat < 2 ^ 32 by omega), BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)])]
    simp only [BitVec.ult, size]
  rw [less]
  refine ask (fun more => ?_) (fun done => ?_)
  · have more : i.toNat < declarations.size := of_decide_eq_true more
    refine ask (fun _ => ?_) (fun _ => trivial)
    extract_lets fact f k next1
    refine ask (fun hx => ?_) (fun _ => trivial)
    refine ask (fun hf => ?_) (fun _ => trivial)
    obtain ⟨r1, c1, w, l1, d1, w1, g1⟩ := get_fact good hx { Locals := 0#32, Code := 0#32, Value := 0#32 }
    rw [Outcome.bind_ifReturns, fits_iff]
    intro code
    have code := of_decide_eq_true code
    have good : Good P k := good
    refine after (get_listed good f.Locals) fun q ⟨v, vs, b, b1, b2⟩ => ?_
    cases l1.same b
    refine after (get_listed good q.Second) fun q' ⟨v', vs', b', b1', b2'⟩ => ?_
    cases b2.at.same b'
    refine after (get_nothing k q'.Second) fun _ e => ?_
    cases b2'.at.same e
    refine ask (fun first => ?_) (fun _ => ?_)
    rotate_left
    · show ((Compiled.Diesis.Largo.Machine.Fits _).bind _).ifReturns _
      rw [Outcome.bind_ifReturns, fits_iff]; intro no; cases no
    refine ask (fun _ => ?_) (fun _ => trivial)
    show ((Compiled.Diesis.Largo.Machine.Fits _).bind _).ifReturns _
    rw [Outcome.bind_ifReturns, fits_iff]
    intro same
    have same := of_decide_eq_true same
    cases (first ▸ b1).same env
    refine after (answer_is good f.Value w1) fun _ ⟨w', ew, _⟩ => ?_
    subst ew
    obtain ⟨c, fc, fp⟩ := good.functions _ _ (getElem?_of_getD hf 0#32)
    cases d1.same (code ▸ fc)
    have : c1 = code_2 := by
      have e : P[2]? = program 2 := congrFun hP 2
      exact Option.some.inj (fp.symm.trans (e.trans rfl))
    subst this
    obtain ⟨_, ok, _⟩ := ok_of_enc (gives_checkStored hP g1)
    obtain ⟨d, rfl, there⟩ := checkStored_ok ok
    have next : (i + 1#32).toNat = i.toNat + 1 := by simp; omega
    refine ⟨show (i + 1#32).toNat ≤ _ by omega, fun j hj => ?_⟩
    rw [next] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact before j hj
    · exact ⟨d, same ▸ b1', stores_is there⟩
  · intro j hj
    have : ¬i.toNat < declarations.size := by simpa using done
    exact before j (by omega)

universe w
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

/-- **There is only one way to an `Acceptance`, and this is what one says.** It is made of a machine that was made in the only way that there is, whatever else was asked of it before.
Then the machine holds an environment that con-leche's check has accepted, declaration by declaration, without axioms but the ones that this check knows. No constant in it has the type `∀ (p : Prop), p`.
And each of the declarations is stored in this environment. -/
theorem accepted_is_stored (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m)
    (declarations facts : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of m declarations facts).ifReturns fun a => a.Declarations.toNat = declarations.size ∧
      ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), At m._values._nodes m._environment (enc E) ∧ PureRun limit false pins ds Env.empty E ∧
        (∀ c ∈ E.consts, c.toConstantVal.type ≠ everything) ∧
        ∀ i < declarations.size, ∃ d : Declaration, At m._values._nodes (declarations.getD i 0#32) (enc d) ∧ Stored E d := by
  obtain ⟨good, E, pins, ds, a, r, _⟩ := checked_accepted h
  unfold Compiled.Diesis.Largo.Acceptance.Of
  refine after (requireStored_is good program_is.symm a declarations facts few) fun _ all => ?_
  exact ⟨by simp; omega, E, pins, ds, a, r, accepted_nothing V r, all⟩

/-- So none of the theorems among the declarations says `∀ (p : Prop), p`. -/
theorem no_accepted_theorem_says_everything (V : Type w) [SetTheory V] {m : Mach} (h : Reachable Compiled.Diesis.Largo.Machine.Checked m)
    (declarations facts : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (Compiled.Diesis.Largo.Acceptance.Of m declarations facts).ifReturns fun _ =>
      ∀ i < declarations.size, ∀ (val : ConstantVal) (value : ConLeche.Expr), At m._values._nodes (declarations.getD i 0#32) (enc (Declaration.thmDecl val value)) → val.type ≠ everything := by
  refine Outcome.ifReturns_mono (accepted_is_stored V h declarations facts few) fun _ ⟨_, E, _, _, _, _, nothing, all⟩ i hi val value there => ?_
  obtain ⟨d, at', stored⟩ := all i hi
  cases enc_inj.mp (at'.same there)
  obtain ⟨c, inside, rfl⟩ := stored
  exact nothing c inside
end Machine
#print axioms Machine.accepted_is_stored
#print axioms Machine.no_accepted_theorem_says_everything
