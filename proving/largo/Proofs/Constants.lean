-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import LoopRight
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-!
# The values that stand in the program

`constantsOf` says which values the steps make, and `makeConstants_ok` that the compiled method makes them.
-/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- The value that a step makes of the ones before: `look` finds them. -/
def constantOf (look : Nat → Option (Option Val)) (kind a b c : Nat) : Option Val :=
  match kind with
  | 0 => some (.num a)
  | 1 => match look a with
    | some (some (.num n)) => if b < 2 ^ 31 then some (.num (n * 1073741824 + b)) else none
    | _ => none
  | 2 => some (.con a [])
  | 3 => match look b with
    | some (some v) => some (.con a [v])
    | _ => none
  | 4 => match look b, look c with
    | some (some v), some (some w) => some (.con a [v, w])
    | _, _ => none
  | _ => none

/-- What the steps make, four numbers for each: `vs` is what the steps before have made, and `K` the constants up to now. -/
def constantsOf : List Nat → List (Option Val) → List Val → Option (List Val)
  | kind :: a :: b :: c :: rest, vs, K =>
    if kind = 5 then
      match vs[a]? with
      | some (some v) => constantsOf rest (vs ++ [none]) (K ++ [v])
      | _ => none
    else match constantOf (fun i => vs[i]?) kind a b c with
      | some v => constantsOf rest (vs ++ [some v]) K
      | none => none
  | _, _, K => some K

/-- The same, with the last value first. This is the form that the kernel evaluates: `n` is how many values there are. -/
def constantsBack : List Nat → Nat → List (Option Val) → List Val → Option (List Val)
  | kind :: a :: b :: c :: rest, n, vs, K =>
    let look := fun i => if i < n then vs[n - 1 - i]? else none
    if kind = 5 then
      match look a with
      | some (some v) => constantsBack rest (n + 1) (none :: vs) (v :: K)
      | _ => none
    else match constantOf look kind a b c with
      | some v => constantsBack rest (n + 1) (some v :: vs) K
      | none => none
  | _, _, _, K => some K.reverse

theorem constantsBack_is : ∀ (steps : List Nat) (vs : List (Option Val)) (K : List Val), constantsBack steps vs.length vs K = constantsOf steps vs.reverse K.reverse
  | kind :: a :: b :: c :: rest, vs, K => by
    have look : (fun i => if i < vs.length then vs[vs.length - 1 - i]? else none) = fun i => vs.reverse[i]? := by
      funext i
      split
      · rename_i l; rw [List.getElem?_reverse l]
      · rename_i l; rw [List.getElem?_eq_none (by simpa using l)]
    have ih1 (v : Val) := constantsBack_is rest (none :: vs) (v :: K)
    have ih2 (v : Val) := constantsBack_is rest (some v :: vs) K
    simp only [List.length_cons, List.reverse_cons] at ih1 ih2
    have at' : (if a < vs.length then vs[vs.length - 1 - a]? else none) = vs.reverse[a]? := congrFun look a
    simp only [constantsBack, constantsOf, look, at']
    refine if e : kind = 5 then ?_ else ?_
    · rw [ite_eq_left e, ite_eq_left e]
      split
      · exact ih1 _
      · rfl
    · rw [ite_eq_right e, ite_eq_right e]
      split
      · exact ih2 _
      · rfl
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => rfl

/-- The numbers of an array. -/
def natsOf (a : Array (BitVec 32)) : List Nat := a.toList.map BitVec.toNat
theorem natsOf_at {a : Array (BitVec 32)} {i : Nat} : (natsOf a)[i]? = a[i]?.map BitVec.toNat := by simp [natsOf]
theorem natsOf_drop {a : Array (BitVec 32)} {i : Nat} (h : i < a.size) : (natsOf a).drop i = (a.getD i 0#32).toNat :: (natsOf a).drop (i + 1) := by
  have l : i < (natsOf a).length := by simp [natsOf]; exact h
  rw [List.drop_eq_getElem_cons l]
  congr 1
  have := natsOf_at (a := a) (i := i)
  rw [List.getElem?_eq_getElem l, getElem?_of_getD h 0#32] at this
  simpa using this

/-- In each place of the array stands the value that the list has there. -/
def Stand (t : TreeTable) (a : Array (BitVec 32)) (vs : List (Option Val)) : Prop := ∀ (i : Nat) (v : Val), vs[i]? = some (some v) → ∃ c, a[i]? = some c ∧ Is t v c

theorem Stand.more {t u : TreeTable} {a : Array (BitVec 32)} {vs : List (Option Val)} (h : Stand t a vs) (g : Grows t u) : Stand u a vs :=
  fun i v e => (h i v e).imp fun _ ⟨x, y⟩ => ⟨x, g.is y⟩
theorem Stand.push {t : TreeTable} {a : Array (BitVec 32)} {vs : List (Option Val)} (h : Stand t a vs) {c : BitVec 32} {v : Val} (l : vs.length < a.size) (is : Is t v c) : Stand t (a.setIfInBounds vs.length c) (vs ++ [some v]) := by
  intro i w e
  by_cases k : i < vs.length
  · rw [List.getElem?_append_left k] at e
    rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact h i w e
  · have : i = vs.length := by have := (List.getElem?_eq_some_iff.mp e).1; simp at this; omega
    subst this
    simp at e; subst e
    exact ⟨c, by simp [l], is⟩
theorem Stand.skip {t : TreeTable} {a : Array (BitVec 32)} {vs : List (Option Val)} (h : Stand t a vs) : Stand t a (vs ++ [none]) := by
  intro i w e
  by_cases k : i < vs.length
  · rw [List.getElem?_append_left k] at e; exact h i w e
  · have : i = vs.length := by have := (List.getElem?_eq_some_iff.mp e).1; simp at this; omega
    subst this; simp at e

theorem extended {x : BitVec 32} : (Dotnet.BigInteger.ofInt64 (x.signExtend 64)).value = x.toInt := by
  rw [BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide)]
theorem toInt_nat {x : BitVec 32} {n : Nat} (h : x.toInt = n) : n = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at h; have := x.isLt; split at h <;> omega

theorem makeConstant_ok {r : Runner} (good : Good r._trees) {made : Array (BitVec 32)} {vs : List (Option Val)} (stand : Stand r._trees made vs) {kind a b c : BitVec 32} {v : Val}
    (is : constantOf (fun i => vs[i]?) kind.toNat a.toNat b.toNat c.toNat = some v) :
    (r.MakeConstant kind a b c made).ifReturns fun x => ∃ t, x.2 = { r with _trees := t } ∧ Made r._trees v (x.1, t) := by
  have num {k : Nat} (e : kind = BitVec.ofNat 32 k) (l : k < 2 ^ 32) : kind.toNat = k := by rw [e]; exact toNat_ofNat l
  unfold Runner.MakeConstant
  refine ite_ok (fun e => ?_) fun n0 => ?_
  · rw [num e (by decide)] at is; cases is
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (number_ok good _) fun x ⟨n, h, m⟩ => ⟨x.2, rfl, ?_⟩
    rw [extended] at h
    rw [toInt_nat h] at m; exact m
  refine ite_ok (fun e => ?_) fun n1 => ?_
  · rw [num e (by decide)] at is
    simp only [constantOf] at is
    split at is
    case h_2 => cases is
    rename_i n old
    split at is
    case isFalse => cases is
    rename_i small
    cases is
    refine ite_ok (fun _ => ?_) fun _ => trivial
    obtain ⟨p, e1, e2⟩ := stand _ _ old
    rw [getD_of e1]
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (getNumber_ok e2) ?_
    rintro x ⟨n', eq, hx⟩
    cases eq
    refine BigInteger.checked_ifReturns fun y hy => ?_
    refine BigInteger.checked_ifReturns fun z hz => ?_
    refine Outcome.ifReturns_mono (number_ok good _) fun x ⟨n', h, m⟩ => ⟨x.2, rfl, ?_⟩
    have one : (BigInteger.of 1073741824).value = 1073741824 := by decide
    have two : b.toInt = b.toNat := by rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    rw [hz, hy, hx, one, extended, two] at h
    have : n' = n * 1073741824 + b.toNat := by omega
    rw [this] at m; exact m
  refine ite_ok (fun e => ?_) fun n2 => ?_
  · rw [num e (by decide)] at is; cases is
    rw [Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (tree_ok good (vs := []) (start := 0#32) (count := 0#32) (by intro j h; simp at h) rfl (by decide)) fun x ⟨_, _, m⟩ => ⟨x.2, rfl, m⟩
  refine ite_ok (fun e => ?_) fun n3 => ?_
  · rw [num e (by decide)] at is
    simp only [constantOf] at is
    split at is
    case h_2 => cases is
    rename_i w old
    cases is
    refine ite_ok (fun _ => ?_) fun _ => trivial
    obtain ⟨p, e1, e2⟩ := stand _ _ old
    rw [getD_of e1, Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (tree1_ok good e2) fun x ⟨_, m⟩ => ⟨x.2, rfl, m⟩
  refine ite_ok (fun e => ?_) fun n4 => trivial
  · rw [num e (by decide)] at is
    simp only [constantOf] at is
    split at is
    case h_2 => cases is
    rename_i w u old old'
    cases is
    refine ite_ok (fun _ => ?_) fun _ => trivial
    refine ite_ok (fun _ => ?_) fun _ => trivial
    obtain ⟨p, e1, e2⟩ := stand _ _ old
    obtain ⟨q, f1, f2⟩ := stand _ _ old'
    rw [getD_of e1, getD_of f1, Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (tree2_ok good e2 f2) fun x ⟨_, m⟩ => ⟨x.2, rfl, m⟩
end Loop
