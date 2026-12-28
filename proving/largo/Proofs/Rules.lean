-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Facts
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
Every rule makes a fact that is right, from facts that are.
-/

namespace Machine
variable {P : List Code} {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- What a rule leaves behind. -/
def Keeps (P : List Code) (m : Mach) (r : BitVec 32 × Mach) : Prop := Good P r.2 ∧ Grows m r.2

theorem state_after (good : Good P m) {t : ValueTable} {i : BitVec 32} {v : Val} (g : GivesValue m._values (i, t) v) {l c : BitVec 32}
    {r : Val} {d : Code} (a : At m._values._nodes l r) (b : CodeAt m._values._nodes m._code c d) (gives : Gives P r d v) :
    (Compiled.Diesis.Largo.Machine.State { m with _values := t } l c i).ifReturns (Keeps P m) := by
  have ⟨more, grows⟩ := good.more g.good g.keeps
  refine Outcome.ifReturns_mono (state_gives more ⟨r, d, v, a.more g.keeps, b.more g.keeps (List.prefix_refl _), g.is, gives⟩) fun _ h => ⟨h.1, grows.trans h.2⟩

/-- A rule starts with the part of the program that it is for. -/
local macro "begin" g:ident "with" n:ident d:ident e:ident k:ident is:ident : tactic =>
  `(tactic| (refine Outcome.ifReturns_mono (get_code $g _ _) fun $n ⟨$d, $e, $k, $is⟩ => ?_))

theorem quoteGives (good : Good P m) (l c : BitVec 32) : (m.QuoteGives l c).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.QuoteGives, Outcome.bind_ifReturns, ValueTable.Node]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i inside
  obtain ⟨r, a⟩ := good.values.each l inside
  obtain ⟨v, rfl, b⟩ := is_quote is k
  exact state_gives good ⟨r, _, _, a, ⟨n, e, is⟩, b, .quote⟩

theorem nothingGives (good : Good P m) (l c : BitVec 32) : (m.NothingGives l c).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.NothingGives, Outcome.bind_ifReturns, ValueTable.Node]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i inside
  obtain ⟨r, a⟩ := good.values.each l inside
  simp only [Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (nothing_gives good.values) fun ⟨i, t⟩ g => ?_
  exact state_after good g a ⟨n, e, .nothing k⟩ .nothing

theorem next_toNat' {x y : BitVec 32} (h : x.slt y = true) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) : x.toNat < y.toNat ∧ (x + 1#32).toNat = x.toNat + 1 := by
  rw [slt_of hx hy, decide_eq_true_eq] at h
  exact ⟨h, by rw [BitVec.toNat_add]; simp; omega⟩

/-- The local with this number, and with it the locals. -/
theorem localValue_is (good : Good P m) (l place : BitVec 32) :
    (m.LocalValue l place).ifReturns fun i => ∃ r v, At m._values._nodes l r ∧ r.args[place.toNat]? = some v ∧ At m._values._nodes i v := by
  simp only [Compiled.Diesis.Largo.Machine.LocalValue, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (throwIfNegative place) fun _ small => ?_
  refine loop_ifReturns (fun s => s = (0#32, l) ∨ ∃ r w, At m._values._nodes l r ∧ At m._values._nodes s.2 w ∧ s.1.toNat ≤ place.toNat ∧
    w.args[place.toNat - s.1.toNat]? = r.args[place.toNat]?) (.inl rfl) ?_
  rintro ⟨i, rest⟩ inv
  have known : ∀ x, At m._values._nodes rest x → ∃ r, At m._values._nodes l r ∧ i.toNat ≤ place.toNat ∧ x.args[place.toNat - i.toNat]? = r.args[place.toNat]? := by
    intro x hx
    rcases inv with h | ⟨r, w, a, b, le, h⟩
    · cases h; exact ⟨x, hx, by simp, by simp⟩
    · exact ⟨r, a, le, by rw [hx.same b]; exact h⟩
  simp only [Compiled.Diesis.Largo.Machine.LocalValue.loop1]
  split
  · rename_i less
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_listed good rest) fun k ⟨v, vs, a, _, b⟩ => ?_
    obtain ⟨r, hr, le, h⟩ := known _ a
    have ⟨lt, next⟩ := next_toNat' less (by omega) small
    refine .inr ⟨r, _, hr, b.at, by simp only [next]; omega, ?_⟩
    rw [← h]
    simp only [next, Val.args]
    rw [show place.toNat - i.toNat = (place.toNat - (i.toNat + 1)) + 1 by omega]; rfl
  · rename_i less
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_listed good rest) fun k ⟨v, vs, a, b, _⟩ => ?_
    obtain ⟨r, hr, le, h⟩ := known _ a
    have : i.toNat = place.toNat := by
      rw [slt_of (by omega) small] at less; simp at less; omega
    rw [this] at h; simp [Val.args] at h
    exact ⟨r, v, hr, h.symm, b⟩

theorem localGives (good : Good P m) (l c : BitVec 32) : (m.LocalGives l c).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.LocalGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  refine Outcome.ifReturns_mono (localValue_is good l n.First) fun i ⟨r, v, a, h, b⟩ => ?_
  exact state_gives good ⟨r, _, v, a, ⟨n, e, .var k⟩, b, .local h⟩

/-- The facts that a rule starts from. -/
local macro "from" g:ident h:ident "with" r:ident c:ident v:ident l:ident d:ident w:ident e:ident "as" f:ident : tactic =>
  `(tactic| (obtain ⟨$r, $c, $v, $l, $d, $w, $e⟩ := get_fact $g $h { Locals := 0#32, Code := 0#32, Value := 0#32 }
             revert $l $d $w
             generalize Array.getD _ (BitVec.toNat _) _ = $f
             intro $l $d $w))

theorem listedGives (good : Good P m) (c x y : BitVec 32) : (m.ListedGives c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.ListedGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  simp only [Outcome.bind_ifReturns, fits_iff]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  intro fit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨a, b, s⟩ := fit
  rw [a] at d1; rw [b] at d2; rw [← s] at l2
  cases l1.same l2
  obtain ⟨c', cs, rfl, p1, p2⟩ := is_listed is k
  cases d1.same p1; cases d2.same p2
  obtain ⟨vs, rfl⟩ := g2.list
  refine Outcome.ifReturns_mono (listed_gives good.values _ _) fun ⟨i, t⟩ ⟨v, ws, a1, a2, g⟩ => ?_
  cases a1.same w1; cases a2.at.same w2
  exact state_after good g l1 ⟨n, e, is⟩ (g1.listed g2)

theorem buildGives (good : Good P m) (c x : BitVec 32) : (m.BuildGives c x).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.BuildGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  simp only [Outcome.bind_ifReturns, fits_iff]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  intro fit
  simp only [decide_eq_true_eq] at fit
  rw [fit] at d1
  obtain ⟨cs, rfl, p1⟩ := is_con is k
  cases d1.same p1
  obtain ⟨vs, rfl⟩ := g1.list
  refine Outcome.ifReturns_mono (tree_gives good.values _ _) fun ⟨i, t⟩ ⟨_, ws, a1, g⟩ => ?_
  cases a1.at.same w1
  exact state_after good g l1 ⟨n, e, is⟩ g1.build

/-- What a search through a list of programs finds. -/
theorem alternative_is (good : Good P m) (list place : BitVec 32) (small : place.toNat < 2 ^ 31) {cs : List Code} (there : CodeAt m._values._nodes m._code list (.con 0 cs)) :
    (m.Alternative list place).ifReturns fun i => ∃ c, cs[place.toNat]? = some c ∧ CodeAt m._values._nodes m._code i c := by
  simp only [Compiled.Diesis.Largo.Machine.Alternative]
  refine loop_ifReturns (fun s => ∃ ds, CodeAt m._values._nodes m._code s.2 (.con 0 ds) ∧ s.1.toNat ≤ place.toNat ∧ ds[place.toNat - s.1.toNat]? = cs[place.toNat]?)
    ⟨cs, there, by simp, by simp⟩ ?_
  rintro ⟨i, rest⟩ ⟨ds, h, le, same⟩
  simp only at h le same
  simp only [Compiled.Diesis.Largo.Machine.Alternative.loop1]
  split <;> rename_i less <;> simp only [Outcome.bind_ifReturns]
  all_goals
    begin good with n d e k is
    obtain ⟨c', cs', rfl, p1, p2⟩ := is_listed is k
    cases h.same ⟨n, e, is⟩
  · have ⟨lt, next⟩ := next_toNat' less (by omega) small
    refine ⟨_, p2, by simp only [next]; omega, ?_⟩
    rw [← same]
    simp only [next]
    rw [show place.toNat - i.toNat = (place.toNat - (i.toNat + 1)) + 1 by omega]; rfl
  · have : i.toNat = place.toNat := by
      rw [slt_of (by omega) small] at less; simp at less; omega
    rw [this] at same; simp at same
    exact ⟨_, same.symm, p1⟩

/-- What the comparison of three lists says. -/
theorem isJoined (good : Good P m) (whole front back : BitVec 32) {w b : Val} {fs : List Val} (hw : At m._values._nodes whole w) (hf : ListAt m._values._nodes front fs)
    (hb : At m._values._nodes back b) : (m.IsJoined whole front back).ifReturns fun _ => w.args = fs ++ b.args := by
  simp only [Compiled.Diesis.Largo.Machine.IsJoined]
  refine loop_ifReturns (fun s => ∃ x gs, At m._values._nodes s.2 x ∧ ListAt m._values._nodes s.1 gs ∧ (x.args = gs ++ b.args → w.args = fs ++ b.args)) ⟨w, fs, hw, hf, id⟩ ?_
  rintro ⟨front, whole⟩ ⟨x, gs, hx, hg, imp⟩
  simp only at hx hg
  simp only [Compiled.Diesis.Largo.Machine.IsJoined.loop1, ValueTable.Node, Outcome.bind_ifReturns]
  split
  case isFalse => trivial
  rename_i inside
  simp only [Outcome.value_ifReturns]
  obtain ⟨n, e, z, is⟩ := hg
  have e' := getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }
  rw [e] at e'
  rw [← Option.some.inj e']
  split
  · rename_i k
    simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns, fits_iff, decide_eq_true_eq]
    refine Outcome.ifReturns_mono (get_listed good whole) fun q ⟨v, vs, a, a1, a2⟩ same => ?_
    cases hx.same a
    obtain ⟨v', vs', h, p1, p2⟩ := is_first is k
    cases h
    rw [← same] at a1
    cases a1.same p1
    exact ⟨_, _, a2.at, p2, fun h => imp (by simpa [Val.args] using h)⟩
  · rename_i k
    simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
    rintro rfl
    cases hx.same hb
    have k2 : n.Kind = 2#32 := z.resolve_right k
    cases is_nothing is k2
    exact imp rfl

theorem chooseGives (good : Good P m) (c x y : BitVec 32) : (m.ChooseGives c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.ChooseGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  intro fit
  rw [fit] at d1
  obtain ⟨c', cs, rfl, p1, p2⟩ := is_case is k
  cases d1.same p1
  refine Outcome.ifReturns_mono (get_tree good f1.Value) fun t ⟨small, vs, a, a'⟩ => ?_
  cases w1.same a
  refine Outcome.ifReturns_mono (alternative_is good _ _ small p2) fun i ⟨b, h, p⟩ same => ?_
  rw [same] at d2
  cases d2.same p
  exact Outcome.ifReturns_mono (isJoined good _ _ _ l2 a' l1) fun _ joined => state_gives good ⟨r1, _, v2, l1, ⟨n, e, is⟩, w2, g1.choose h g2 joined⟩

theorem countGivesForZero (good : Good P m) (c x y : BitVec 32) : (m.CountGivesForZero c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.CountGivesForZero, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq, Bool.and_eq_true, BigInteger.eq]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  rintro ⟨a, b, s⟩
  rw [a] at d1; rw [b] at d2; rw [s] at l2
  cases l1.same l2
  obtain ⟨c', z', s', rfl, p1, p2, p3⟩ := is_natCase is k
  cases d1.same p1; cases d2.same p2
  refine Outcome.ifReturns_mono (get_number good f1.Value) fun t ⟨q, eq, h⟩ zero => ?_
  rw [eq] at zero
  have : q = 0 := by simpa [show (BigInteger.of 0).value = 0 from by decide] using zero
  subst this
  cases w1.same h
  exact state_gives good ⟨r1, _, v2, l1, ⟨n, e, is⟩, w2, g1.zero g2⟩

theorem countGivesForOthers (good : Good P m) (c x y : BitVec 32) : (m.CountGivesForOthers c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.CountGivesForOthers, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq, Bool.and_eq_true, BigInteger.eq]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  rintro ⟨a, b⟩
  rw [a] at d1; rw [b] at d2
  obtain ⟨c', z', s', rfl, p1, p2, p3⟩ := is_natCase is k
  cases d1.same p1; cases d2.same p3
  refine Outcome.ifReturns_mono (get_listed good f2.Locals) fun t ⟨v, vs, h, h1, h2⟩ same => ?_
  cases l2.same h
  rw [same] at h2
  cases l1.same h2.at
  refine Outcome.ifReturns_mono (get_number good t.First) fun t' ⟨q, eq, h'⟩ => ?_
  cases h1.same h'
  refine Outcome.ifReturns_mono (get_number good f1.Value) fun t'' ⟨q', eq', h''⟩ => ?_
  cases w1.same h''
  refine BigInteger.checked_ifReturns fun sum hs one => ?_
  rw [eq', hs, eq] at one
  have : q' = q + 1 := by rw [show (BigInteger.of 1).value = 1 from by decide] at one; omega
  subst this
  exact state_gives good ⟨_, _, v2, l1, ⟨n, e, is⟩, w2, g1.succ g2 rfl⟩

theorem letGives (good : Good P m) (c x y : BitVec 32) : (m.LetGives c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.LetGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq, Bool.and_eq_true]
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  rintro ⟨a, b⟩
  rw [a] at d1; rw [b] at d2
  obtain ⟨c', b', rfl, p1, p2⟩ := is_lete is k
  cases d1.same p1; cases d2.same p2
  refine Outcome.ifReturns_mono (get_listed good f2.Locals) fun t ⟨v, vs, h, h1, h2⟩ ⟨same1, same2⟩ => ?_
  cases l2.same h
  rw [same1] at h1; rw [same2] at h2
  cases l1.same h2.at; cases w1.same h1
  exact state_gives good ⟨_, _, v2, l1, ⟨n, e, is⟩, w2, g1.lete g2 rfl⟩

theorem callGives (good : Good P m) (c x y : BitVec 32) : (m.CallGives c x y).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.CallGives, Outcome.bind_ifReturns]
  begin good with n d e k is
  split
  case isFalse => trivial
  rename_i hx
  split
  case isFalse => trivial
  rename_i hy
  have no : ∀ f : Unit → Outcome (BitVec 32 × Mach), ((Compiled.Diesis.Largo.Machine.Fits false).bind f).ifReturns (Keeps P m) := fun f => trivial
  split
  case isFalse => exact no _
  rename_i a
  split
  case isFalse => trivial
  rename_i hf
  split
  case isFalse => exact no _
  rename_i b
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
  revert a b
  from good hx with r1 c1 v1 l1 d1 w1 g1 as f1
  from good hy with r2 c2 v2 l2 d2 w2 g2 as f2
  intro a b s
  obtain ⟨c'', fc, fp⟩ := good.functions _ _ (getElem?_of_getD hf 0#32)
  rw [a] at d1; rw [b] at d2; rw [s] at l2
  obtain ⟨cs, rfl, p1⟩ := is_call is k
  cases d1.same p1; cases d2.same fc
  obtain ⟨vs, rfl⟩ := g1.list
  cases l2.same w1
  exact state_gives good ⟨r1, _, v2, l1, ⟨n, e, is⟩, w2, g1.call fp g2⟩
end Machine
