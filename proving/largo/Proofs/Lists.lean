-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Loading
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
The rule that takes a whole list of programs in one step.
-/

namespace Machine
variable {P : List Code} {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem listGives (good : Good P m) (l c : BitVec 32) (others : Array (BitVec 32)) (start : BitVec 32) : (m.ListGives l c others start).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.ListGives, Outcome.bind_ifReturns, ValueTable.Node]
  split
  case isFalse => trivial
  rename_i inside
  obtain ⟨r, hr⟩ := good.values.each l inside
  simp only [Outcome.value_ifReturns]
  -- the values so far, the last one first, and what the rest of the list has to give
  refine loop_ifReturns (fun s => ∃ vs, s.2.1.toNat = vs.length ∧ s.2.2.1.size = 16 ∧ Stack (At m._values._nodes) s.2.2.1 vs ∧
    ∀ ds us, CodeAt m._values._nodes m._code s.1 (.con 0 ds) → Gives P r (.con 0 ds) (.con 0 us) →
      ∃ cs, CodeAt m._values._nodes m._code c (.con 0 cs) ∧ Gives P r (.con 0 cs) (.con 0 (vs.reverse ++ us)))
    ⟨[], rfl, by simp, trivial, fun ds us a g => ⟨ds, a, g⟩⟩ ?_
  rintro ⟨rest, count, values, next⟩ ⟨vs, hc, size, stack, imp⟩
  simp only at hc size stack imp
  simp only [Compiled.Diesis.Largo.Machine.ListGives.loop1]
  split
  case isFalse => trivial
  rename_i there
  have hn := getElem?_of_getD there { Kind := 0#32, First := 0#32, Second := 0#32, Third := 0#32 }
  split
  · -- the end of the list: the values are put together from the last one on
    rename_i k
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (nothing_gives good.values) fun ⟨i, t⟩ g => ?_
    obtain ⟨cs, code, gives⟩ := imp [] [] ⟨_, hn, .nothing k⟩ .nothing
    refine loop_ifReturns (fun s => ∃ ws us, s.1.toNat = ws.length ∧ Stack (At m._values._nodes) values ws ∧ vs.reverse = ws.reverse ++ us ∧
      GivesValue m._values (s.2.2.2, { _nodes := s.2.1, _places := s.2.2.1 }) (.con 0 us)) ⟨vs, [], hc, stack, by simp, g⟩ ?_
    rintro ⟨count, nodes, places, result⟩ ⟨ws, us, hc, stack, eq, g⟩
    simp only at hc g
    simp only [Compiled.Diesis.Largo.Machine.ListGives.loop1.loop1]
    split
    · split
      case isFalse => trivial
      rename_i inside
      cases ws with
      | nil =>
        have : (count - 1#32).toNat = 2 ^ 32 - 1 := by
          have : count = 0#32 := BitVec.eq_of_toNat_eq hc
          subst this; rfl
        omega
      | cons w ws =>
        simp only [List.length_cons] at hc
        have next : (count - 1#32).toNat = ws.length := by rw [BitVec.toNat_sub]; simp; omega
        obtain ⟨⟨i, e, hw⟩, stack⟩ := stack
        have e' := getElem?_of_getD inside 0#32
        rw [next, e] at e'
        simp only [Outcome.bind_ifReturns]
        rw [next, ← Option.some.inj e']
        refine Outcome.ifReturns_mono (listed_gives g.good _ _) fun ⟨j, t'⟩ ⟨v, us', a, b, g'⟩ => ?_
        cases a.same (hw.more g.keeps); cases b.at.same g.is
        exact ⟨ws, w :: us, next, stack, by rw [eq]; simp, g'.good, g.keeps.trans g'.keeps, g'.is⟩
    · rename_i zero
      have : count.toNat = 0 := by
        have h : ws.length ≤ 16 := by
          cases ws with
          | nil => simp
          | cons w ws => obtain ⟨⟨i, e, _⟩, _⟩ := stack; have := (Array.getElem?_eq_some_iff.mp e).1; simp; omega
        rw [slt_of (by decide) (by omega)] at zero; simpa using zero
      cases ws with
      | cons w ws => simp only [List.length_cons] at hc; omega
      | nil =>
        simp only [List.reverse_nil, List.nil_append] at eq
        simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
        subst eq
        rw [List.append_nil] at gives
        exact state_after good g hr code gives
  · -- one more program
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_code good rest _) fun n ⟨d, e, k, is⟩ => ?_
    obtain ⟨c1, cs1, rfl, p1, p2⟩ := is_listed is k
    split
    case isFalse => trivial
    rename_i there1
    have h1 := getElem?_of_getD there1 { Kind := 0#32, First := 0#32, Second := 0#32, Third := 0#32 }
    -- whatever gives the value of this program, the rest goes on in the same way
    have go : ∀ (i next' : BitVec 32) (v : Val), At m._values._nodes i v → Gives P r c1 v → count.toNat < values.size →
        ∃ vs', (count + 1#32).toNat = vs'.length ∧ (values.setIfInBounds count.toNat i).size = 16 ∧ Stack (At m._values._nodes) (values.setIfInBounds count.toNat i) vs' ∧
          ∀ ds us, CodeAt m._values._nodes m._code n.Second (.con 0 ds) → Gives P r (.con 0 ds) (.con 0 us) →
            ∃ cs, CodeAt m._values._nodes m._code c (.con 0 cs) ∧ Gives P r (.con 0 cs) (.con 0 (vs'.reverse ++ us)) := by
      intro i _ v hv gv room
      refine ⟨v :: vs, by rw [BitVec.toNat_add, List.length_cons, ← hc]; simp; omega, by simpa using size, stack.push hc room hv, fun ds us a g => ?_⟩
      cases p2.same a
      obtain ⟨cs, code, gives⟩ := imp _ _ ⟨n, e, is⟩ (gv.listed g)
      exact ⟨cs, code, by simpa using gives⟩
    obtain ⟨n1, e1, is1⟩ := p1
    rw [h1] at e1; cases e1
    split
    · rename_i k1
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (localValue_is good l _) fun i ⟨r', v, a, h, b⟩ => ?_
      cases a.same hr
      split
      case isFalse => trivial
      rename_i room
      have : c1 = .var (m._code.getD n.First.toNat { Kind := 0#32, First := 0#32, Second := 0#32, Third := 0#32 }).First.toNat := is1.same (.var k1)
      subst this
      exact go i next v b (.local h) (of_decide_eq_true room)
    split
    · rename_i k1
      split
      case isFalse => trivial
      rename_i room
      obtain ⟨v, rfl, b⟩ := is_quote is1 k1
      exact go _ next v b .quote (of_decide_eq_true room)
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    rename_i hx
    simp only [Outcome.bind_ifReturns, fits_iff]
    obtain ⟨r1, d1, v1, l1, q1, w1, g1⟩ := get_fact good hx { Locals := 0#32, Code := 0#32, Value := 0#32 }
    revert l1 q1 w1
    generalize m._facts.getD _ _ = f1
    intro l1 q1 w1 fit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
    rw [fit.1] at q1; rw [fit.2] at l1
    cases l1.same hr
    cases q1.same ⟨_, h1, is1⟩
    split
    case isFalse => trivial
    rename_i room
    exact go _ (next + 1#32) v1 w1 g1 (of_decide_eq_true room)
end Machine
