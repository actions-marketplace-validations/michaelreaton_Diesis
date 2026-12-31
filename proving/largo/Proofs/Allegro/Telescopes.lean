-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Keeps
import Allegro.Depth
import Allegro.Meaning
import ConLeche.Verify.Rules.RedBridge
import ConLeche.Model.Rules.UnitSound
import ConLeche.Rules.Rigid
import ConLeche.Verify.IotaReduct
open ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What follows from con-leche's rules about constructors with all their arguments, about recursors and about structures. No number and no table is in here. -/

namespace Allegro
variable {env : Env}

/-! ### Lists of equal terms -/

theorem DefEqList.all_refl {d : Nat} : ∀ as : List Expr, DefEqList env d as as
  | [] => .nil
  | _ :: as => .cons .refl (DefEqList.all_refl as)
theorem DefEqList.append {d : Nat} : ∀ {as bs : List Expr}, DefEqList env d as bs → ∀ {as' bs'}, DefEqList env d as' bs' → DefEqList env d (as ++ as') (bs ++ bs')
  | _, _, .nil, _, _, k => k
  | _, _, .cons h t, _, _, k => .cons h (DefEqList.append t k)
theorem DefEqList.reverse {d : Nat} : ∀ {as bs : List Expr}, DefEqList env d as bs → DefEqList env d as.reverse bs.reverse
  | _, _, .nil => .nil
  | _, _, .cons h t => by rw [List.reverse_cons, List.reverse_cons]; exact DefEqList.append (DefEqList.reverse t) (.cons h .nil)
theorem DefEqList.take {d : Nat} : ∀ {as bs : List Expr}, DefEqList env d as bs → ∀ n, DefEqList env d (as.take n) (bs.take n)
  | _, _, .nil, n => by simp; exact .nil
  | _, _, .cons h t, 0 => .nil
  | _, _, .cons h t, n + 1 => .cons h (DefEqList.take t n)
theorem DefEqList.drop {d : Nat} : ∀ {as bs : List Expr}, DefEqList env d as bs → ∀ n, DefEqList env d (as.drop n) (bs.drop n)
  | _, _, .nil, n => by simp; exact .nil
  | _, _, .cons h t, 0 => .cons h t
  | _, _, .cons h t, n + 1 => DefEqList.drop t n

/-! ### Binders -/

theorem peelPis_less : ∀ {n k : Nat} {e : Expr}, k ≤ n → (peelPis n e).isSome = true → (peelPis k e).isSome = true
  | _, 0, _, _, _ => rfl
  | n + 1, k + 1, .forallE _ b, h, p => peelPis_less (n := n) (k := k) (e := b) (by omega) (by simpa [peelPis] using p)
  | n + 1, _ + 1, .bvar _, _, p | n + 1, _ + 1, .fvar _ _, _, p | n + 1, _ + 1, .sort _, _, p | n + 1, _ + 1, .const _ _, _, p | n + 1, _ + 1, .app _ _, _, p
  | n + 1, _ + 1, .lam _ _, _, p | n + 1, _ + 1, .letE _ _ _, _, p | n + 1, _ + 1, .lit _, _, p | n + 1, _ + 1, .proj _ _ _, _, p => by simp [peelPis] at p

theorem peelPis_instantiate {a : Expr} {k c : Nat} {e : Expr} (h : (peelPis k e).isSome = true) : (peelPis k (e.instantiate1 a c)).isSome = true := by
  obtain ⟨r, e'⟩ := Option.isSome_iff_exists.mp h
  rw [ConLeche.Model.Rules.peelPis_instantiate1 k c e']; rfl

/-- After fewer arguments than there are binders a function type is left. -/
theorem residual_pi : ∀ (as : List Expr) {C : Expr}, (peelPis (as.length + 1) C).isSome = true → ∃ ty b, ConLeche.piResidual C as = some (.forallE ty b)
  | [], .forallE ty b, _ => ⟨ty, b, rfl⟩
  | a :: as, .forallE ty b, h => residual_pi as (C := b.instantiate1 a) (peelPis_instantiate (by simpa [peelPis] using h))
  | [], .bvar _, p | [], .fvar _ _, p | [], .sort _, p | [], .const _ _, p | [], .app _ _, p | [], .lam _ _, p | [], .letE _ _ _, p | [], .lit _, p | [], .proj _ _ _, p => by simp [peelPis] at p
  | _ :: _, .bvar _, p | _ :: _, .fvar _ _, p | _ :: _, .sort _, p | _ :: _, .const _ _, p | _ :: _, .app _ _, p | _ :: _, .lam _ _, p | _ :: _, .letE _ _ _, p | _ :: _, .lit _, p | _ :: _, .proj _ _ _, p => by simp [peelPis] at p

theorem residual_snoc : ∀ (as : List Expr) {C ty b : Expr} (a : Expr), ConLeche.piResidual C as = some (.forallE ty b) → ConLeche.piResidual C (as ++ [a]) = some (b.instantiate1 a)
  | [], C, ty, b, a, h => by simp only [ConLeche.piResidual, Option.some.injEq] at h; subst h; rfl
  | c :: as, .forallE t b', ty, b, a, h => by simp only [List.cons_append, ConLeche.piResidual] at h ⊢; exact residual_snoc as a h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h
  | _ :: _, .lam _ _, _, _, _, h | _ :: _, .letE _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by simp [ConLeche.piResidual] at h

theorem certs_snoc {d : Nat} {a ta : Expr} (i : Infer env .full d a ta) : ∀ (as : List Expr) {C ty b : Expr}, CertsF env d C as → ConLeche.piResidual C as = some (.forallE ty b) → DefEq env d ta ty → CertsF env d C (as ++ [a])
  | [], C, ty, b, _, h, e => by simp only [ConLeche.piResidual, Option.some.injEq] at h; subst h; exact .cert i e .nil
  | c :: as, _, ty, b, .cert i' e' r, h, e => .cert i' e' (certs_snoc i as r (by simpa only [ConLeche.piResidual] using h) e)

/-- **A constructor with all its arguments, if it has a type at the full grade, has the type that its declared type says, and each argument belongs where it stands.** -/
theorem spine_typed {d : Nat} {f C : Expr} (hf : ∀ t, Infer env .full d f t → t = C) : ∀ (n : Nat) (as : List Expr), as.length = n → (peelPis n C).isSome = true → ∀ t, Infer env .full d (mkAppN f as) t →
    ConLeche.piResidual C as = some t ∧ CertsF env d C as
  | 0, as, len, _, t, i => by
    cases List.length_eq_zero_iff.mp len
    exact ⟨congrArg some (hf t i).symm, .nil⟩
  | n + 1, as, len, p, t, i => by
    obtain ⟨bs, a, rfl⟩ : ∃ bs a, as = bs ++ [a] := (List.eq_nil_or_concat as).elim (fun h => by simp [h] at len) fun ⟨bs, a, h⟩ => ⟨bs, a, by simpa using h⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len
    rw [mkAppN_append] at i
    cases i with
    | app i' r j e =>
      obtain ⟨p1, p2⟩ := spine_typed hf n bs len (peelPis_less (Nat.le_succ n) p) _ i'
      obtain ⟨ty, b, q⟩ := residual_pi bs (C := C) (by rw [len]; exact p)
      rw [q] at p1
      cases p1
      cases Red.rigid r trivial
      exact ⟨residual_snoc bs a q, certs_snoc (j rfl) bs p2 q (e rfl)⟩

theorem constant_typed {d : Nat} {c : Name} {us : List Level} {ci : ConstantInfo} (h : env.find? c = some ci) (t : Expr) (i : Infer env .full d (.const c us) t) : t = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us := by
  cases i with
  | const h' _ => cases h.symm.trans h'; rfl

/-! ### Levels -/

theorem isAlwaysZero_of {l : Level} (h : ∀ φ, l.eval φ ≤ Level.eval φ .zero) : Level.zeroWhereZero .zero l = true := by
  have z : l.isAlwaysZero = true := ConLeche.Level.isAlwaysZero_iff.mpr fun φ => Nat.le_zero.mp (h φ)
  unfold Level.isAlwaysZero at z
  unfold Level.zeroWhereZero
  split at z
  · rename_i q; rw [q]; rfl
  · cases z

/-! ### What a recursor puts in the place of a value -/

section
variable (wf : EnvWF env)
include wf

/-- The free variables of the type of a term, in head normal form, are ones of the term. -/
theorem leaves_type {d : Nat} {g : Grade} {e t t' : Expr} (w : WS d e) (i : Infer env g d e t) (r : Red env d t t') : ∀ l ∈ t'.fvarLeaves, l ∈ e.fvarLeaves := fun l h =>
  ((Derived.scopedIn wf).2 i (S := (· ∈ e.fvarLeaves)) ⟨ws.2 w, fun _ => id⟩).2 l (Derived.leaves wf r l h)

omit wf in
theorem leaves_app : ∀ {as : List Expr} {f : Expr} {l : Nat × Expr}, l ∈ (mkAppN f as).fvarLeaves ↔ l ∈ f.fvarLeaves ∨ ∃ a ∈ as, l ∈ a.fvarLeaves
  | [], f, l => by simp [mkAppN]
  | a :: as, f, l => by simp only [mkAppN, leaves_app (as := as), fvarLeaves, List.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]

omit wf in
theorem leaves_arg {e a : Expr} (h : a ∈ e.getAppArgs) {l : Nat × Expr} (q : l ∈ a.fvarLeaves) : l ∈ e.fvarLeaves := by
  rw [← mkAppN_getApp e]; exact leaves_app.mpr (.inr ⟨a, h, q⟩)

omit wf in
theorem scoped_app {d : Nat} : ∀ {as : List Expr} {f : Expr}, WS d (mkAppN f as) ↔ WS d f ∧ ∀ a ∈ as, WS d a
  | [], f => by simp [mkAppN]
  | a :: as, f => by simp only [mkAppN, scoped_app (as := as), WS, List.mem_cons, forall_eq_or_imp, and_assoc]

omit wf in
theorem wscopedB_of {d : Nat} {e : Expr} (h : WS d e) : e.wscopedB d = true := WScoped.to_wscopedB (ws.2 h)

theorem rescueK {d : Nat} {major tm tmaj tf tp ttp : Expr} {v : Level} {n c T : Name} {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {cvj cvT : ConstantVal} {cnP cnF : Nat} {us : List Level} {caps : IndCaps} (w : WS d major)
    (h1 : env.find? n = some (.recInfo cv mI rP true [rl])) (h2 : rl.ctor = c) (h3 : env.find? c = some (.ctorInfo cvj cnP cnF T)) (h4 : env.find? T = some (.indInfo cvT caps))
    (i : Infer env .io d major tm) (r : Red env d tm tmaj) (hd : tmaj.getAppFn = .const T us) (ls : us.length = cvj.levelParams.length) (few : cnP ≤ tmaj.getAppArgs.length)
    (closed : (mkAppN (.const c us) (tmaj.getAppArgs.take cnP)).looseBVarsBounded 0 = true) (j : Infer env .io d (mkAppN (.const c us) (tmaj.getAppArgs.take cnP)) tf) (e : DefEq env d tmaj tf)
    (p : Infer env .io d major tp) (q : Infer env .io d tp ttp) (s : Red env d ttp (.sort v)) (z : Level.isEquiv v .zero = true) : Red env d major (mkAppN (.const c us) (tmaj.getAppArgs.take cnP)) := by
  subst h2
  have wt : WS d tmaj := r.scoped wf (i.scoped wf w)
  refine .rescueK h1 rfl h3 h4 i r hd ls.symm few rfl (wscopedB_of (scoped_app.2 ⟨trivial, fun a h => ws.1 ((ws.2 wt).getAppArgs a (List.mem_of_mem_take h))⟩)) closed ?_ j e p q s z
  refine List.all_eq_true.mpr fun l hl => ?_
  rw [List.contains_iff_mem]
  rcases leaves_app.mp hl with h | ⟨a, h, h'⟩
  · simp [fvarLeaves] at h
  · exact leaves_type wf w i r l (leaves_arg (List.mem_of_mem_take h) h')

theorem rescueEta {d : Nat} {major tm tmaj : Expr} {n c T : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj cvT : ConstantVal} {cnP cnF : Nat} {us : List Level} {caps : IndCaps} {tbl : ProjTable} (w : WS d major)
    (h1 : env.find? n = some (.recInfo cv mI rP isK [rl])) (h2 : rl.ctor = c) (h3 : env.find? c = some (.ctorInfo cvj cnP cnF T)) (h4 : env.find? T = some (.indInfo cvT caps)) (ht : env.findTable? T = some tbl) (eta : caps.eta = true)
    (hc : tbl.ctor = c) (hl : cvj.levelParams = cvT.levelParams) (i : Infer env .io d major tm) (r : Red env d tm tmaj) (hd : tmaj.getAppFn = .const T us) (ls : us.length = cvT.levelParams.length) (all : tmaj.getAppArgs.length = tbl.numParams)
    (closed : (mkAppN (.const c us) (tmaj.getAppArgs ++ etaProjs T major tbl.numFields)).looseBVarsBounded 0 = true) : Red env d major (mkAppN (.const c us) (tmaj.getAppArgs ++ etaProjs T major tbl.numFields)) := by
  subst h2
  have wt : WS d tmaj := r.scoped wf (i.scoped wf w)
  have inside : ∀ a ∈ tmaj.getAppArgs ++ etaProjs T major tbl.numFields, WS d a ∧ ∀ l ∈ a.fvarLeaves, l ∈ major.fvarLeaves := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact ⟨ws.1 ((ws.2 wt).getAppArgs a h), fun l h' => leaves_type wf w i r l (leaves_arg h h')⟩
    · exact ⟨projs w _ a h, by simp only [etaProjs, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; exact fun l h => by simpa [fvarLeaves] using h⟩
  refine .rescueEta (tbl := tbl) h1 h3 h4 ?_ i r hd all ls (by rw [hc]; rfl) (wscopedB_of (scoped_app.2 ⟨trivial, fun a h => (inside a h).1⟩)) closed ?_
  · rw [ht]; unfold etaRescueTable?; simp [eta, hc, hl]
  refine List.all_eq_true.mpr fun l hl => ?_
  rw [List.contains_iff_mem]
  rcases leaves_app.mp hl with h | ⟨a, h, h'⟩
  · simp [fvarLeaves] at h
  · exact (inside a h).2 l h'

omit wf in
/-- A recursor meets a constructor that needs no proof, or for which there is one. -/
theorem iota_step {d : Nat} {e major : Expr} {c cj T : Name} {us usj : List Level} {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule} (h1 : e.getAppFn = .const c us)
    (h2 : env.find? c = some (.recInfo cv mI rP isK rules)) (h3 : e.getAppArgs.length = mI + 1) (h4 : us.length = cv.levelParams.length) (h5 : Red env d (e.getAppArgs.getD mI (.bvar 0)) major) (h6 : major.getAppFn = .const cj usj)
    (h7 : env.find? cj = some (.ctorInfo cvj cnP cnF T)) (h8 : rules.find? (fun r => r.ctor == cj) = some rl) (h9 : major.getAppArgs.length = cnP + rl.nfields) (h10 : (peelPis (mI + 1) cv.type).isSome = true)
    (h11 : iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true ∨ FitsAt env d e major) :
    Red env d e (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
  have pis : (peelPis e.getAppArgs.length (cv.type.instantiateLevelParams cv.levelParams us)).isSome = true := by rw [h3]; exact ConLeche.Rules.peelPis_isSome_instantiateLevelParams _ _ _ h10
  rcases h11 with free | fits
  · exact .iota (c3 := false) (residual := .bvar 0) h1 h2 h3 h4 h5 h6 h7 h8 h9 (.stored (by rw [recFireComparands_fst_length]; exact free)) nofun nofun pis nofun nofun nofun
  · obtain ⟨a, b, c, r⟩ := fits h1 h2 h6 h7 h8
    by_cases q : mI = rP
    · exact .iota (c3 := true) (residual := .bvar 0) h1 h2 h3 h4 h5 h6 h7 h8 h9 (.use .three) (fun _ => a) (fun _ => b) pis (fun _ => c) (fun _ h => absurd q h) (fun _ h => absurd q h)
    · obtain ⟨residual, p, i⟩ := r q
      exact .iota (c3 := true) (residual := residual) h1 h2 h3 h4 h5 h6 h7 h8 h9 (.use .three) (fun _ => a) (fun _ => b) pis (fun _ => c) (fun _ _ => p) (fun _ _ => i)

/-! ### Fields that are proofs -/

omit wf in
theorem opened_append : ∀ (n : Nat) {e r : Expr} {i : Nat} {fvs : List Expr} {ty b : Expr}, openPisAtFvars n e i = some (fvs, r) → r = .forallE ty b → ∃ fvs', openPisAtFvars (n + 1) e i = some (fvs', b.instantiate1 (.fvar (i + n) ty))
  | 0, e, r, i, fvs, ty, b, h, q => by simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; subst q; exact ⟨[.fvar i ty], rfl⟩
  | n + 1, .forallE dom body, r, i, fvs, ty, b, h, q => by
    simp only [openPisAtFvars] at h
    split at h
    · rename_i fs e' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨fvs', k⟩ := opened_append n h' q
      refine ⟨.fvar i dom :: fvs', ?_⟩
      rw [openPisAtFvars]; simp only [k]
      rw [show i + 1 + n = i + (n + 1) by omega]
    · cases h
  | _ + 1, .bvar _, _, _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, _, _, h, _ | _ + 1, .sort _, _, _, _, _, _, h, _ | _ + 1, .const _ _, _, _, _, _, _, h, _ | _ + 1, .app _ _, _, _, _, _, _, h, _
  | _ + 1, .lam _ _, _, _, _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, _, _, _, h, _ | _ + 1, .lit _, _, _, _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, _, _, _, h, _ => by simp [openPisAtFvars] at h
end

/-! ### Two values of a structure without fields -/

theorem unit_shape {T c : Name} {us : List Level} {w : Expr} {cvT cvj : ConstantVal} {caps : IndCaps} {tbl : ProjTable} {cnP cnF : Nat} {F : Name} (h1 : w.getAppFn = .const T us) (h2 : env.find? T = some (.indInfo cvT caps)) (eta : caps.eta = true)
    (ls : us.length = cvT.levelParams.length) (ht : env.findTable? T = some tbl) (hc : tbl.ctor = c) (all : w.getAppArgs.length = tbl.numParams) (none : tbl.numFields = 0) (h3 : env.find? c = some (.ctorInfo cvj cnP cnF F))
    (p : (peelPis tbl.numParams cvj.type).isSome = true) : ∃ tele, unitLikeShape env w = some (tele, 0) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (ConLeche.Rules.peelPis_isSome_instantiateLevelParams cvj.levelParams us _ p)
  unfold unitLikeShape
  simp only [h1, h2, eta, ls, ht, all, hc, h3, unitFieldTele, hr, none]
  exact ⟨_, rfl⟩
end Allegro
