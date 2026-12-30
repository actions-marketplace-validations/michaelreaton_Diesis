-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Shapes
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules of a recursor become facts. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit ask after)
variable {E : Env} {j : M} {nm : W → Name} {m : M} {T : Table}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- The rules from this place on, if none before it is for the constructor. -/
theorem ruleAt_is (h : Joined E j) (list place c : W) {n : Name} {rs : List RecRule} (hc : At (V j) c (enc n)) (hl : At (V j) list (enc rs)) : (j.RuleAt list place c).ifReturns fun r => r.slt 0#32 = false →
    ∃ pre rl rest, rs = pre ++ rl :: rest ∧ At (V j) r (enc (rl :: rest)) ∧ (∀ q ∈ pre, q.ctor ≠ n) ∧ (place = 0#32 → pre = []) := by
  unfold Compiled.Diesis.Rules.Rules.RuleAt
  refine loop_ifReturns (fun s => ∃ pre rest, rs = pre ++ rest ∧ At (V j) s.1 (enc rest) ∧ (∀ q ∈ pre, q.ctor ≠ n) ∧ (place = 0#32 → pre = [] ∧ s.2 = 0#32)) ⟨[], rs, rfl, hl, by simp, fun z => ⟨rfl, z⟩⟩ ?_
  rintro s ⟨pre, rest, e, a, no, start⟩
  unfold Compiled.Diesis.Rules.Rules.RuleAt.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun _ => fun q => absurd q (by decide)) fun z => ?_
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons rl rest =>
    refine ask (fun _ _ => ⟨pre, rl, rest, e, a, no, fun z => (start z).1⟩) fun more => ?_
    refine after (branch0 h a (by inside)) fun q hq => ?_
    refine after (branch0 h (v := enc rl) hq (by inside)) fun q' hq' => ?_
    refine after (Machine.areSame_is h.largo hc (w := enc rl.ctor) hq') fun d hd => ?_
    refine ask (fun _ => fun q => absurd q (by decide)) fun other => ?_
    refine after (branch1 h a (by inside)) fun q2 hq2 => ?_
    refine ⟨pre ++ [rl], rest, by rw [e]; simp, hq2, fun q there => ?_, fun z => absurd (start z).2 more⟩
    rcases List.mem_append.mp there with old | new
    · exact no q old
    · cases List.mem_singleton.mp new; exact fun same => other (hd.mpr (by rw [same]))

theorem rule_found {n : Name} {pre rest : List RecRule} {rl : RecRule} (no : ∀ q ∈ pre, q.ctor ≠ n) (yes : rl.ctor = n) : (pre ++ rl :: rest).find? (fun r => r.ctor == n) = some rl := by
  rw [List.find?_append, List.find?_eq_none.mpr fun q hq => by simpa using no q hq]
  simp [yes]

/-- The length of a list, or a number that no list has. -/
theorem length_is (h : Joined E j) (list : W) {ls : List Level} (hl : At (V j) list (enc ls)) : (j.Length list).ifReturns fun r => r = 4294967295#32 ∨ r.toNat = ls.length := by
  unfold Compiled.Diesis.Rules.Rules.Length
  refine loop_ifReturns (fun s => ∃ rest : List Level, At (V j) s.1 (enc rest) ∧ s.2.toNat < 2 ^ 31 ∧ s.2.toNat + rest.length = ls.length) ⟨ls, hl, by simp, by simp⟩ ?_
  rintro s ⟨rest, a, small, e⟩
  unfold Compiled.Diesis.Rules.Rules.Length.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun z => ?_) fun z => ?_
  · cases rest with
    | nil => exact .inr (by simpa using e)
    | cons x xs => rw [enc_cons, z] at et; injection et with q _; simp at q
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons x xs =>
    refine ask (fun few => ?_) fun _ => .inl rfl
    refine after (branch1 h a (by inside)) fun q hq => ?_
    have few : s.2.toNat < 2 ^ 24 := by
      have := range32 s.2
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
    have up := next_count small
    refine ⟨xs, hq, by simp only [up]; omega, by simp only [up]; simp only [List.length_cons] at e; omega⟩

theorem levels_count (h : Joined E j) (a : Agrees j nm) {c : W} (k : (constant j c).Kind ≠ 0#32) {ci : ConstantInfo} (found : E.find? (nm c) = some ci) : (node j (constant j c).Levels).Third.toNat = ci.toConstantVal.levelParams.length ∧ ci.toConstantVal.levelParams.length < 2 ^ 31 := by
  have g := h.good nm a
  obtain ⟨ls, l, e⟩ := g.constants.parameters _ k
  obtain ⟨ci', _, found', params, _⟩ := g.constants.type _ k
  cases found.symm.trans found'
  obtain ⟨_, l', _, n, small⟩ := g.isLevels l.kinds
  rw [← l.one l'] at n small
  rw [params, n, e, List.length_map]
  rw [e, List.length_map] at small
  exact ⟨rfl, small⟩

/-- The environment has noted that the family is never a proposition. -/
theorem isNeverProposition_is (h : Joined E j) (family levels : W) : (j.IsNeverProposition family levels).ifReturns fun r => r = true → ∀ nm, Agrees j nm →
    ∃ cvT caps, E.find? (nm family) = some (.indInfo cvT caps) ∧ caps.neverZero = true ∧ levels.toNat = cvT.levelParams.length ∧ cvT.levelParams.length < 2 ^ 31 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.IsNeverProposition
  refine reading (g0.constant _) ?_
  refine ask (fun _ => nofun) fun known => ?_
  obtain ⟨ci, all, found⟩ := h.entry known
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => nofun
  subst k
  obtain ⟨cvT, caps, rfl⟩ := tag_family et
  refine after (branchAt h all 1 (by decide) (by inside)) fun q hq => ?_
  have hq : At (V j) q (enc caps) := hq
  refine after (branchAt h hq 5 (by decide) (by inside)) fun q' hq' => ?_
  have hq' : At (V j) q' (enc caps.neverZero) := hq'
  refine after (Machine.tag_is h.largo hq') fun t' ⟨vs', et'⟩ => ?_
  refine ask (fun k => ?_) fun _ => nofun
  subst k
  refine reading (g0.term _) ?_
  intro e nm a
  have e := of_decide_eq_true e
  obtain ⟨n, small⟩ := levels_count h a known (found nm a)
  refine ⟨cvT, caps, found nm a, ?_, by rw [← e]; exact n, small⟩
  cases z : caps.neverZero with
  | true => rfl
  | false => rw [z] at et'; injection et' with q _; simp at q

theorem ruleIs_joined (h : Joined E j) (name place constructor leading fields family right : W) : (j.RuleIs name place constructor leading fields family right).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.RuleIs
  refine reading (g0.constant _) ?_
  refine reading (g0.constant _) ?_
  extract_lets v1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_false] at k
  obtain ⟨known, known', pos, low, neg, few, neg', few'⟩ := k
  have small : leading.toNat < 2 ^ 24 := small_of (by decide) neg few
  have small' : fields.toNat < 2 ^ 20 := small_of (by decide) neg' few'
  obtain ⟨ci, all, found⟩ := h.entry known
  obtain ⟨ci', all', found'⟩ := h.entry known'
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := tag_recursor et
  refine after (Machine.tag_is h.largo all') fun t' ⟨vs', et'⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cvj, cnP, cnF, F, rfl⟩ := tag_constructor et'
  refine after (branchAt h all 4 (by decide) (by inside)) fun q5 h5 => ?_
  have h5 : At (V j) q5 (enc rules) := h5
  refine ask (fun _ => ?_) fun _ => trivial
  have rn := h.roomNames; have sn := h.sizeNames
  have := range32 constructor; have := range32 j._nameCount
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at pos low
  have cnz : constructor ≠ 0#32 := by intro z; subst z; simp at pos
  have clow : constructor.toNat < j._nameCount.toNat := by omega
  refine after (ruleAt_is h _ _ _ (a0 constructor cnz clow) h5) fun q6 h6 => ?_
  refine ask (fun _ => h) fun there => ?_
  simp only [Bool.not_eq_true] at there
  obtain ⟨pre, rl, rest, split_, h6, no, first⟩ := h6 there
  refine after (branch0 h h6 (by inside)) fun q7 h7 => ?_
  have h7 : At (V j) q7 (enc rl) := h7
  refine reading (pairAt_is h _) ?_
  refine after (branch0 h h7 (by inside)) fun q9 h9 => ?_
  refine after (nameAt h (n := rl.ctor) h9) fun b hn => ?_
  refine ask (fun e1 => ?_) fun _ => h
  have hn := hn e1
  have no : ∀ q ∈ pre, q.ctor ≠ rl.ctor := fun q hq => by rw [← hn nm0 a0]; exact no q hq
  refine after (branchAt h h7 1 (by decide) (by inside)) fun q11 h11 => ?_
  refine after (numberAt h (n := rl.nfields) h11) fun b hb' => ?_
  refine ask (fun e2 => ?_) fun _ => h
  have nf := hb' e2
  refine after (branchAt h all 2 (by decide) (by inside)) fun q13 h13 => ?_
  refine after (numberAt h (n := rP) h13) fun b hb'' => ?_
  refine ask (fun e3 => ?_) fun _ => h
  have rp := hb'' e3
  refine reading (g0.term _) ?_
  refine reading (kind_is _) ?_
  refine reading (isTerm_is _) ?_
  refine ask (fun tk => ?_) fun _ => h
  have tk := of_decide_eq_true tk
  refine after (branchAt h h7 3 (by decide) (by inside)) fun q18 h18 => ?_
  have h18 : At (V j) q18 (enc rl.rhs) := h18
  refine ask (fun ev => ?_) fun _ => h
  have up : (leading + fields).toNat = leading.toNat + fields.toNat := by bv_omega
  refine after (under_is g0 _ _ _ (by rw [up]; omega)) fun under hu => ?_
  refine ask (fun _ => h) fun nz => ?_
  have below := hu.resolve_left nz
  rw [up] at below
  refine after (branchAt h h7 2 (by decide) (by inside)) fun q20 h20 => ?_
  have h20 : At (V j) q20 (enc rl.fire) := h20
  refine after (Machine.tag_is h.largo h20) fun t21 ⟨vs21, e21⟩ => ?_
  extract_lets v2 next1 next3 v3
  have body : ∀ nm, Agrees j nm → Ex (table j) nm under (rl.rhs.lamBody (rP + rl.nfields)) := fun nm a => by
    obtain ⟨x, i, v⟩ := h.pairs nm a right (by intro z; rw [z, g0.first] at tk; simp at tk)
    rw [rp, nf]
    exact below.body (thing_term i tk (ev ▸ v) h18)
  have plain : v2 = true → rl.fire = .plain := fun e => by
    have e : t21 = 0#32 := of_decide_eq_true e
    subst e
    cases q : rl.fire with
    | plain => rfl
    | _ => rw [q] at e21; injection e21 with q _; simp at q
  -- the marks are right
  have finish : ∀ marks : W, marks.toNat < 16 → (has marks 1#32 = true → rl.fire = .plain) → (has marks 4#32 = true → rules = [rl]) → (has marks 8#32 = true → isK = true) →
      (has marks 2#32 = true → iotaNoCert E.find? isK F (recFireLevelCount rl cvj.levelParams) = true) →
      (j.Say ((21#32 ||| (marks <<< 5#32)) ||| (fields <<< 9#32)) name under constructor).ifReturns fun r => Joined E r.2 := by
    intro marks hm m1 m4 m8 m2
    obtain ⟨p0, p1, p2⟩ := marks_parts marks fields hm small'
    have e := shifted 21#32 marks fields 4 (by decide)
    obtain ⟨q1, q2⟩ := fact_parts 21#32 (marks ||| fields <<< 4#32) (by decide) (.inl p0)
    refine h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => ?_
    rw [show (21#32 ||| (marks <<< 5#32)) ||| (fields <<< 9#32) = 21#32 ||| ((marks ||| fields <<< 4#32) <<< 5#32) from e]
    refine .rule (by rw [says_of]; exact q1) (by rw [number_of, q2, p1]; exact small') (body nm a) ?_
    rw [number_of, q2, p1]
    have mark : ∀ k : W, 15#32 &&& k = k → has (marks ||| fields <<< 4#32) k = has marks k := fun k hk => by unfold has; rw [and_part _ _ k p2 hk]
    rw [mark 1#32 (by decide), mark 4#32 (by decide), mark 8#32 (by decide), mark 2#32 (by decide)]
    exact ⟨cv, mI, rP, isK, rules, rl, cvj, cnP, cnF, F, found nm a, by rw [split_, hn nm a]; exact rule_found no rfl, found' nm a, nf, by rw [nf], m1, m4, m8, m2⟩
  have step : ∀ marks : W, (marks = 0#32 ∨ marks = 1#32 ∨ marks = 4#32 ∨ marks = 5#32) → (has marks 1#32 = true → rl.fire = .plain) → (has marks 4#32 = true → rules = [rl]) → (next3 marks).ifReturns fun r => Joined E r.2 := by
    intro marks which m1 m4
    simp only [next3]
    refine after (branchAt h all 3 (by decide) (by inside)) fun q22 h22 => ?_
    have h22 : At (V j) q22 (enc isK) := h22
    refine after (Machine.tag_is h.largo h22) fun t23 ⟨vs23, e23⟩ => ?_
    have none8 : has marks 8#32 = false := by rcases which with rfl | rfl | rfl | rfl <;> decide
    have none2 : has marks 2#32 = false := by rcases which with rfl | rfl | rfl | rfl <;> decide
    have low : marks.toNat < 16 := by rcases which with rfl | rfl | rfl | rfl <;> decide
    refine ask (fun k => ?_) fun _ => ?_
    · subst k
      have isK' : isK = true := by
        cases isK with
        | true => rfl
        | false => injection e23 with q _; simp at q
      refine finish _ (by rcases which with rfl | rfl | rfl | rfl <;> decide) (fun q => m1 ?_) (fun q => m4 ?_) (fun _ => isK') fun _ => by rw [isK']; rfl
      · rcases which with rfl | rfl | rfl | rfl <;> revert q <;> decide
      · rcases which with rfl | rfl | rfl | rfl <;> revert q <;> decide
    have same : (j.Say ((21#32 ||| (marks <<< 5#32)) ||| (fields <<< 9#32)) name under constructor).ifReturns fun r => Joined E r.2 :=
      finish _ low m1 m4 (fun q => by rw [none8] at q; cases q) fun q => by rw [none2] at q; cases q
    refine after (branchAt h all' 3 (by decide) (by inside)) fun q24 h24 => ?_
    refine after (nameAt h (n := F) h24) fun b hf => ?_
    refine ask (fun e4 => ?_) fun _ => same
    have hf := hf e4
    have last : ∀ levels : W, (∀ n : Nat, n < 2 ^ 31 → levels.toNat = n → recFireLevelCount rl cvj.levelParams = n) → ((j.IsNeverProposition family levels).bind fun r26 =>
        j.Say ((21#32 ||| ((if r26 = true then marks ||| 2#32 else marks) <<< 5#32)) ||| (fields <<< 9#32)) name under constructor).ifReturns fun r => Joined E r.2 := by
      intro levels hl
      refine after (isNeverProposition_is h family levels) fun b hb => ?_
      cases b with
      | false => exact same
      | true =>
        obtain ⟨cvT, caps, there, never, count, small⟩ := hb rfl nm0 a0
        rw [hf nm0 a0] at there
        refine finish _ (by rcases which with rfl | rfl | rfl | rfl <;> decide) (fun q => m1 ?_) (fun q => m4 ?_) (fun q => ?_) fun _ => ?_
        · rcases which with rfl | rfl | rfl | rfl <;> revert q <;> decide
        · rcases which with rfl | rfl | rfl | rfl <;> revert q <;> decide
        · exfalso; rcases which with rfl | rfl | rfl | rfl <;> revert q <;> decide
        · rw [hl _ small count]
          simp only [iotaNoCert, ctorFamily, there, never, Bool.true_and, beq_self_eq_true, Bool.or_true]
    refine ask (fun p => ?_) fun notPlain => ?_
    · refine reading (g0.term _) ?_
      refine last _ fun n small e => ?_
      rw [recFireLevelCount, plain p]
      rw [← e]; exact (levels_count h a0 known' (found' nm0 a0)).1.symm
    · obtain ⟨ls, l1, l2⟩ : ∃ ls : List Level, ((enc rl.fire).part 0 = enc ls ∧ 0 < (enc rl.fire).args.length) ∧ recFireLevelCount rl cvj.levelParams = ls.length := by
        cases q : rl.fire with
        | plain =>
          refine absurd (show decide (t21 = 0#32) = true from ?_) notPlain
          rw [q] at e21; injection e21 with r _; exact decide_eq_true (BitVec.eq_of_toNat_eq (by simpa using r.symm))
        | nested ls _ => exact ⟨ls, ⟨rfl, by inside⟩, by simp only [recFireLevelCount, q]⟩
        | levels ls => exact ⟨ls, ⟨rfl, by inside⟩, by simp only [recFireLevelCount, q]⟩
      refine after (branchAt h h20 0 (by decide) l1.2) fun q28 h28 => ?_
      rw [l1.1] at h28
      refine after (length_is h _ h28) fun len hlen => ?_
      refine last _ fun n small e => ?_
      rcases hlen with rfl | hlen
      · rw [← e] at small; exact absurd small (by decide)
      · rw [l2, ← hlen, e]
  have v3is : v3 = 0#32 ∨ v3 = 1#32 := by simp only [v3]; split <;> simp
  have v3plain : has v3 1#32 = true → rl.fire = .plain := fun q => by
    simp only [v3] at q; split at q
    · rename_i p; exact plain p
    · exact absurd q (by decide)
  refine ask (fun z => ?_) fun _ => ?_
  · refine after (branch1 h h6 (by inside)) fun q30 h30 => ?_
    have h30 : At (V j) q30 (enc rest) := h30
    refine after (Machine.tag_is h.largo h30) fun t31 ⟨vs31, e31⟩ => ?_
    split
    · rename_i last
      subst last
      refine step _ (by rcases v3is with e | e <;> rw [e] <;> decide) (fun q => v3plain ?_) fun _ => ?_
      · rcases v3is with e | e <;> rw [e] at q ⊢ <;> revert q <;> decide
      · rw [split_, first z]
        cases rest with
        | nil => rfl
        | cons x xs => rw [enc_cons] at e31; injection e31 with q _; simp at q
    · exact step _ (by rcases v3is with e | e <;> rw [e] <;> decide) v3plain fun q => by exfalso; rcases v3is with e | e <;> rw [e] at q <;> revert q <;> decide
  · exact step _ (by rcases v3is with e | e <;> rw [e] <;> decide) v3plain fun q => by exfalso; rcases v3is with e | e <;> rw [e] at q <;> revert q <;> decide

theorem thing_levels {N : Compiled.Diesis.Largo.TreeTable} {t v : W} {x : Thing} {e : List Level} (i : Is T nm t x) (is : kind (T.node t) = 21#32 ∨ kind (T.node t) = 22#32) (a : At N v (encThing x)) (b : At N v (enc e)) : Lvs T nm t e := by
  cases x with
  | levels e' => cases Machine.enc_inj.mp (a.same b); exact i
  | level => have := Lv.range i; rcases is with q | q <;> rw [q] at this <;> simp at this
  | term => have := Ex.range i; rcases is with q | q <;> rw [q] at this <;> simp at this

theorem ruleLevelsAre_joined (h : Joined E j) (name place constructor levels : W) : (j.RuleLevelsAre name place constructor levels).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.RuleLevelsAre
  refine reading (g0.constant _) ?_
  extract_lets v1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_false] at k
  obtain ⟨known, pos, low⟩ := k
  obtain ⟨ci, all, found⟩ := h.entry known
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := tag_recursor et
  refine after (branchAt h all 4 (by decide) (by inside)) fun q5 h5 => ?_
  have h5 : At (V j) q5 (enc rules) := h5
  refine ask (fun _ => ?_) fun _ => trivial
  have rn := h.roomNames; have sn := h.sizeNames
  have := range32 constructor; have := range32 j._nameCount
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at pos low
  have cnz : constructor ≠ 0#32 := by intro z; subst z; simp at pos
  have clow : constructor.toNat < j._nameCount.toNat := by omega
  refine after (ruleAt_is h _ _ _ (a0 constructor cnz clow) h5) fun q6 h6 => ?_
  refine ask (fun _ => h) fun there => ?_
  simp only [Bool.not_eq_true] at there
  obtain ⟨pre, rl, rest, split_, h6, no, first⟩ := h6 there
  refine after (branch0 h h6 (by inside)) fun q7 h7 => ?_
  have h7 : At (V j) q7 (enc rl) := h7
  refine after (branch0 h h7 (by inside)) fun q9 h9 => ?_
  refine after (nameAt h (n := rl.ctor) h9) fun b hn => ?_
  refine ask (fun e1 => ?_) fun _ => h
  have hn := hn e1
  have no : ∀ q ∈ pre, q.ctor ≠ rl.ctor := fun q hq => by rw [← hn nm0 a0]; exact no q hq
  refine after (branchAt h h7 2 (by decide) (by inside)) fun q8 h8 => ?_
  have h8 : At (V j) q8 (enc rl.fire) := h8
  refine reading (pairAt_is h _) ?_
  refine after (Machine.tag_is h.largo h8) fun t10 ⟨vs10, e10⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  obtain ⟨ls, fire⟩ : ∃ ls, rl.fire = .levels ls := by
    cases q : rl.fire with
    | levels ls => exact ⟨ls, rfl⟩
    | _ => rw [q] at e10; injection e10 with q _; simp at q
  refine reading (g0.term _) ?_
  refine reading (kind_is _) ?_
  refine ask (fun kl => ?_) fun _ => h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at kl
  refine after (branch0 h h8 (by rw [fire]; inside)) fun q13 h13 => ?_
  rw [fire] at h13
  have h13 : At (V j) q13 (enc ls) := h13
  refine ask (fun ev => ?_) fun _ => h
  refine h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => .ruleLevels (ls := ls) (by rw [says_of]; decide) ?_ ⟨cv, mI, rP, isK, rules, rl, found nm a, by rw [split_, hn nm a]; exact rule_found no rfl, fire⟩
  obtain ⟨x, i, v⟩ := h.pairs nm a levels (by intro z; rw [z, g0.first] at kl; simp at kl)
  exact thing_levels i kl (ev ▸ v) h13
end Allegro
