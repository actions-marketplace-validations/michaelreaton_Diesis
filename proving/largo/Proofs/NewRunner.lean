-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import MakingConstants
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-!
# A new object

`new_ok`: if the numbers that the constructor gets are a program, then the object that it makes has this program and its tables are in order.
-/
namespace Loop
open Machine (Val Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem copyNumbers_ok (a : Array (BitVec 32)) (few : a.size < 2 ^ 31) : (Runner.Copy a).ifReturns fun b => b = a := by
  unfold Runner.Copy
  extract_lets v1
  have vn : v1.toNat = a.size := toNat_ofNat (by omega)
  have vn' : (BitVec.ofNat 32 a.size).toNat = a.size := vn
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine loop_ifReturns (fun s => s.1.toNat ≤ v1.toNat ∧ s.2.size = v1.toNat ∧ ∀ j, j < s.1.toNat → s.2[j]? = a[j]?) ⟨by simp, by simp, by simp⟩ ?_
  rintro ⟨x, b⟩ ⟨le, size, done⟩
  dsimp only at le size done ⊢
  unfold Runner.Copy.loop1
  refine ite_ok (fun lt => ?_) fun ge => ?_
  · obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    refine ite_ok (fun i1 => ?_) fun _ => trivial
    refine ite_ok (fun i2 => ?_) fun _ => trivial
    refine ⟨by dsimp only; omega, by simpa using size, fun j k => ?_⟩
    dsimp only at k ⊢
    by_cases e : j = x.toNat
    · subst e; rw [getElem?_of_getD i1 0#32]; simp [i2]
    · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact done j (by omega)
  · rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    apply Array.ext_getElem?
    intro j
    by_cases k : j < x.toNat
    · exact done j k
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem newTrees_ok : TreeTable.new.ifReturns Good := by
  refine ⟨by decide, by simp, by simp, fun k h e ne => ?_⟩
  simp [Array.getElem?_replicate] at e; exact absurd e.2.symm ne

variable {K : List Val} {D : Giving}

theorem answers_all (D : Giving) : AnswerTable.new.ifReturns fun a => ∀ t, Answers t D a := by
  cases e : AnswerTable.new with
  | value a => intro t; have := answers_new t D; rw [e] at this; exact this
  | _ => trivial

theorem new_ok {code starts counts remembered constants : Array (BitVec 32)} (s1 : code.size < 2 ^ 31) (s0 : starts.size < 2 ^ 31) (s4 : remembered.size < 2 ^ 31) (s2 : counts.size ≤ 2 ^ 20) (s3 : constants.size < 2 ^ 30)
    (small : ∀ (f n : Nat), (natsOf counts)[f]? = some n → n < 256)
    (program : ∀ (f s n : Nat), (natsOf starts)[f]? = some s → (natsOf counts)[f]? = some n → ∀ vs w, vs.length = n → Rest (fun q => (natsOf code)[q]?) K D s vs w → D f vs w)
    (made : constantsOf (natsOf constants) [] [] = some K) :
    (Runner.new code starts counts remembered constants).ifReturns fun r => Fixed (fun q => (natsOf code)[q]?) K D r ∧ Tables r._trees K D r := by
  unfold Runner.new
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono newTrees_ok fun t good => ?_
  refine Outcome.ifReturns_mono (answers_all D) fun a answers => ?_
  refine Outcome.ifReturns_mono new_index fun x index => ?_
  refine Outcome.ifReturns_mono (copyNumbers_ok code s1) fun _ e => ?_; subst e
  refine Outcome.ifReturns_mono (copyNumbers_ok starts s0) fun _ e => ?_; subst e
  refine Outcome.ifReturns_mono (copyNumbers_ok counts (by omega)) fun _ e => ?_; subst e
  refine Outcome.ifReturns_mono (copyNumbers_ok remembered s4) fun _ e => ?_; subst e
  refine Outcome.ifReturns_mono (makeConstants_ok (by exact good) s3 made) ?_
  rintro _ ⟨t', cs, rfl, good', consts⟩
  refine ⟨⟨fun q c e => by rw [natsOf_at]; show Option.map _ _ = _; rw [e]; rfl, s1, fun f s n e1 e2 vs w l h => ?_, fun f n e => ?_, s2⟩, consts, good', .refl _, answers t', by show (Array.replicate (65536#32).toNat 0#32).size ≤ _; simp, index _⟩
  · exact program f _ _ (by rw [natsOf_at]; exact congrArg _ e1) (by rw [natsOf_at]; exact congrArg _ e2) vs w l h
  · exact small f _ (by rw [natsOf_at]; exact congrArg _ e)
end Loop
