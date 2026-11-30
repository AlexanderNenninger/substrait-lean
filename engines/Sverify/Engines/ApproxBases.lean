import Sverify.Engines.ApproxBasis
import Sverify.Engines.ProfileReportCases

/-!
# The bases of an unreached option, over an approximate table's results (#2539 C2b)

`Rel.allowed_of_basis` (ruling 309) shows an option unreached on every reference result
by one of three bases: the issue analysis reports no issue in its scope, the plan holds
no double, or no group is empty. Here the same bases are read on the results an
approximate table `vt` allows (`Rel.HitsAllI vt`), where an approximate `SUM` may make a
value the reference would not: the issue analysis is the one over those results
(`Rel.mayIssuesA_sound`).
-/

namespace Substrait

open Functions (Ctor)

variable [Boxes.Ambient]

/-! ## The issue basis -/

/-- **A call or aggregate in an issue option's scope is an issue** on the results `vt`
allows (`Rel.HasIssueAllI`), for a plan whose loose rows hold every row it runs on
(`Rel.looseSubI`). -/
theorem Rel.hasIssueAllI_of_hitsAllI {vt : ProfileTable} {cat : Catalog} {os : List String}
    (hos : ∀ o ∈ os, o ∈ issueOptions) :
    ∀ (u : Bool) {r : Rel}, r.looseSubI = true → r.issueAbsorbs os = true →
      r.HitsAllI vt cat (InScope os) → ∃ p, r.HasIssueAllI vt cat u p
  | _, .read _, _, _, h | _, .values _ _, _, _, h => h.elim
  | _, .distinct _, hl, _, _ | _, .unnest _ _, hl, _, _ => by simp [Rel.looseSubI] at hl
  | _, .filter r c, hl, hab, h => by
    rcases h with h | ⟨i, hi, row, hrow, hh⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos true (r := r) hl hab h
      exact ⟨p, .inl hp⟩
    · obtain ⟨i', hi', hsub⟩ := Rel.sub_looseI (r := r) hl hi
      obtain ⟨p, hp⟩ := Expr.issues_of_hits hos hh
      exact ⟨p, .inr (.inl ⟨i', hi', row, hsub row hrow, hp⟩)⟩
  | u, .project r es, hl, hab, h => by
    rcases h with h | ⟨i, hi, row, hrow, e, he, hh⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos u (r := r) hl hab h
      exact ⟨p, .inl hp⟩
    · obtain ⟨p, hp⟩ := Expr.issues_of_hits hos hh
      cases u
      · exact ⟨p, .inr (.inl ⟨i, hi, row, hrow, e, he, hp⟩)⟩
      · obtain ⟨i', hi', hsub⟩ := Rel.sub_looseI (r := r) hl hi
        exact ⟨p, .inr (.inl ⟨i', hi', row, hsub row hrow, e, he, hp⟩)⟩
  | u, .emit r _, hl, hab, h | u, .fetch r _ _, hl, hab, h | u, .orderBy r _, hl, hab, h =>
    hasIssueAllI_of_hitsAllI hos u (r := r) hl hab h
  | u, .cross a b, hl, hab, h | u, .unionAll a b, hl, hab, h => by
    simp only [Rel.looseSubI, Rel.issueAbsorbs, Bool.and_eq_true] at hl hab
    rcases h with h | h
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos u (r := a) hl.1 hab.1 h
      exact ⟨p, .inl hp⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos u (r := b) hl.2 hab.2 h
      exact ⟨p, .inr hp⟩
  | _, .join a b ty on, hl, hab, h => by
    simp only [Rel.issueAbsorbs, Bool.and_eq_true] at hab
    -- The right side's loose rows: all of them (inner), or the same set (left).
    have hb : b.looseSubI = true ∧ ∀ {y : Relation}, b.AllowedI vt Impl.lean cat y →
        ∃ y', b.loose.AllowedI vt Impl.lean cat y' ∧ ∀ row ∈ y, row ∈ y' := by
      cases ty
      · simp only [Rel.looseSubI, Bool.and_eq_true] at hl
        exact ⟨hl.2, fun hy => Rel.sub_looseI hl.2 hy⟩
      · simp only [Rel.looseSubI, Bool.and_eq_true] at hl
        exact ⟨hl.2, fun hy => by
          obtain ⟨y', hy', hiff⟩ := Rel.looseExact_memI hl.1.2 hy
          exact ⟨y', hy', fun row h => (hiff row).mpr h⟩⟩
    have ha : a.looseSubI = true := by cases ty <;> simp_all [Rel.looseSubI]
    rcases h with h | h | ⟨x, y, hx, hy, xr, hxr, yr, hyr, hh⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos true (r := a) ha hab.1 h
      exact ⟨p, .inl hp⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos true (r := b) hb.1 hab.2 h
      exact ⟨p, .inr (.inl hp)⟩
    · obtain ⟨x', hx', hxs⟩ := Rel.sub_looseI ha hx
      obtain ⟨y', hy', hys⟩ := hb.2 hy
      obtain ⟨p, hp⟩ := Expr.issues_of_hits hos hh
      exact ⟨p, .inr (.inr (.inl ⟨x', hx', y', hy', xr, hxs xr hxr, yr, hys yr hyr, hp⟩))⟩
  | _, .semi a b _ on, hl, hab, h => by
    simp only [Rel.looseSubI, Rel.issueAbsorbs, Bool.and_eq_true] at hl hab
    rcases h with h | h | ⟨x, y, hx, hy, xr, hxr, yr, hyr, hh⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos true (r := a) hl.1 hab.1 h
      exact ⟨p, .inl hp⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos true (r := b) hl.2 hab.2 h
      exact ⟨p, .inr (.inl hp)⟩
    · obtain ⟨x', hx', hxs⟩ := Rel.sub_looseI hl.1 hx
      obtain ⟨y', hy', hys⟩ := Rel.sub_looseI hl.2 hy
      obtain ⟨p, hp⟩ := Expr.issues_of_hits hos hh
      exact ⟨p, .inr (.inr (.inl ⟨x', hx', y', hy', xr, hxs xr hxr, yr, hys yr hyr, hp⟩))⟩
  | u, .window r _ _ fns, hl, hab, h => by
    simp only [Rel.issueAbsorbs, Bool.and_eq_true, List.all_eq_true] at hab
    rcases h with h | ⟨i, -, m, hm, s, -, ⟨rw, hr, gos, hg, o, ho, hoos, -⟩⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos u (r := r) hl hab.1 h
      exact ⟨p, .inl hp⟩
    · have := hab.2 m hm o (by rw [AggFn.groupOptions_eq hr hg]; exact ho)
      simp at this
      exact absurd hoos this
  | u, .aggregate r gs ms, hl, hab, h => by
    simp only [Rel.issueAbsorbs, Bool.and_eq_true, List.all_eq_true] at hab
    rcases h with h | ⟨i, hi, ⟨row, hrow, e, he, hh⟩ | ⟨m, hm, s, ⟨grp, hgrp, hp⟩, hh⟩⟩
    · obtain ⟨p, hp⟩ := hasIssueAllI_of_hitsAllI hos u (r := r) hl hab.1 h
      exact ⟨p, .inl hp⟩
    · obtain ⟨p, hp⟩ := Expr.issues_of_hits hos hh
      cases u
      · exact ⟨p, .inr (.inl ⟨i, hi, row, hrow, e, he, hp⟩)⟩
      · obtain ⟨i', hi', hsub⟩ := Rel.sub_looseI (r := r) hl hi
        exact ⟨p, .inr (.inl ⟨i', hi', row, hsub row hrow, e, he, hp⟩)⟩
    · rcases Measure.issue_of_scope (hab.2 m hm) hp hh with ⟨hs, hok⟩ | hn
      · exact ⟨_, .inr (.inr (.inl ⟨i, hi, .inl ⟨m, hm, hs, rfl, grp, hgrp, hok⟩⟩))⟩
      · exact ⟨_, .inr (.inr (.inl ⟨i, hi, .inr (.inl ⟨m, hm, rfl, grp, hgrp, hn⟩)⟩))⟩

/-- **The issue basis over an approximate table**: where the issue analysis over the
results `vt` allows (`Rel.mayIssuesA … true`) reports no issue, no call of an absorbable
plan is in an issue option's scope on any of those results. -/
theorem Rel.not_hitsAllI_of_noIssues {vt : ProfileTable} (hap : vt.Approx) {cat : Catalog}
    (hcat : cat.WF) {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI vt cat) {os : List String} (hos : ∀ o ∈ os, o ∈ issueOptions) {r : Rel}
    (hwf : r.WF cat) (hsm : r.SmallAllI vt cat) (hl : r.looseSubI = true)
    (hab : r.issueAbsorbs os = true) (hm : r.mayIssuesA cat A F T true false = []) :
    ¬r.HitsAllI vt cat (InScope os) := fun h => by
  obtain ⟨p, hp⟩ := Rel.hasIssueAllI_of_hitsAllI hos false hl hab h
  have := Rel.mayIssuesA_sound hap hcat hA hF hT hwf hsm p hp
  rw [hm] at this; exact absurd this (List.not_mem_nil)

end Substrait
