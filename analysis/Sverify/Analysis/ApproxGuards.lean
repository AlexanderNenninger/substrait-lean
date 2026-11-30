import Sverify.Analysis.Guards
import Sverify.Analysis.ApproxIssues

/-!
# Guard elimination over an engine's approximate choices (#2539 C2)

`Rel.guardFree_sound` runs a plan with unchecked functions and gets `Rel.eval`. Here the
same holds of every result an approximate table allows (`Rel.AllowedI t I`): where the
issue analysis over those results (`Rel.mayIssuesA … true`) reports only assumed issues,
a result `t` allows with faithful functions `I` is one it allows with Lean's.
-/

namespace Substrait

variable [Boxes.Ambient]

omit [Boxes.Ambient] in
/-- Each related pair's left element is one of the list's. -/
theorem Forall2.withMem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall2 R l l' → Forall2 (fun a b => a ∈ l ∧ R a b) l l'
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨List.mem_cons_self .., h⟩
      ((Forall2.withMem t).weaken fun _ _ ⟨hm, hr⟩ => ⟨List.mem_cons_of_mem _ hm, hr⟩)

/-! ## The loose plan has the rows -/

/-- `loose` of a plan `Rel.looseExact` admits has, for each result `t` allows, one with
the same rows. -/
theorem Rel.looseExact_memI {t : ProfileTable} {cat : Catalog} :
    ∀ {r : Rel}, r.looseExact = true → ∀ {i : Relation}, r.AllowedI t Impl.lean cat i →
      ∃ i', r.loose.AllowedI t Impl.lean cat i' ∧ ∀ row, row ∈ i' ↔ row ∈ i
  | .read _, _, _, h | .values _ _, _, _, h | .fetch _ _ _, _, _, h | .window _ _ _ _, _, _, h
  | .aggregate _ _ _, _, _, h => ⟨_, h, fun _ => .rfl⟩
  | .filter _ _, h, _, _ | .join _ _ .inner _, h, _, _ | .semi _ _ _ _, h, _, _
  | .unnest _ _, h, _, _ | .distinct _, h, _, _ => by simp [looseExact] at h
  | .project r es, h, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', he⟩ := looseExact_memI (r := r) h hi
    refine ⟨i'.map fun row => row ++ es.map (·.eval row), ⟨i', hi', rfl⟩, fun row => ?_⟩
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (he x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (he x).mpr hx, e⟩⟩
  | .emit r m, h, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', he⟩ := looseExact_memI (r := r) h hi
    refine ⟨i'.map fun row => m.map (row.getD · .null), ⟨i', hi', rfl⟩, fun row => ?_⟩
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (he x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (he x).mpr hx, e⟩⟩
  | .orderBy r _, h, _, ⟨i, hi, hp, _⟩ => by
    obtain ⟨i', hi', he⟩ := looseExact_memI (r := r) h hi
    exact ⟨i', hi', fun row => (he row).trans hp.mem_iff.symm⟩
  | .cross a b, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseExact, Bool.and_eq_true] at h
    obtain ⟨x', hx', hex⟩ := looseExact_memI h.1 hx
    obtain ⟨y', hy', hey⟩ := looseExact_memI h.2 hy
    refine ⟨crossRows x' y', ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff, mem_crossRows, mem_crossRows]
    exact ⟨fun ⟨u, hu, v, hv, e⟩ => ⟨u, (hex u).mp hu, v, (hey v).mp hv, e⟩,
      fun ⟨u, hu, v, hv, e⟩ => ⟨u, (hex u).mpr hu, v, (hey v).mpr hv, e⟩⟩
  | .unionAll a b, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseExact, Bool.and_eq_true] at h
    obtain ⟨x', hx', hex⟩ := looseExact_memI h.1 hx
    obtain ⟨y', hy', hey⟩ := looseExact_memI h.2 hy
    refine ⟨x' ++ y', ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff, List.mem_append, List.mem_append, hex, hey]
  | .join a b .left on, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseExact, Bool.and_eq_true] at h
    obtain ⟨x', hx', hex⟩ := looseExact_memI h.1 hx
    obtain ⟨y', hy', hey⟩ := looseExact_memI h.2 hy
    refine ⟨x'.flatMap fun row => leftJoinRow on (b.loose.arity cat) y' row,
      ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff]
    simp only [List.mem_flatMap, mem_leftJoinRow, loose_arity]
    have hy : ∀ (P : Row → Prop), (∀ z ∈ y', P z) ↔ ∀ z ∈ y, P z :=
      fun P => ⟨fun h z hz => h z ((hey z).mpr hz), fun h z hz => h z ((hey z).mp hz)⟩
    have hy' : ∀ (P : Row → Prop), (∃ z ∈ y', P z) ↔ ∃ z ∈ y, P z :=
      fun P => ⟨fun ⟨z, hz, h⟩ => ⟨z, (hey z).mp hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, (hey z).mpr hz, h⟩⟩
    constructor
    · rintro ⟨u, hu, hm⟩
      refine ⟨u, (hex u).mp hu, ?_⟩
      rwa [hy', hy] at hm
    · rintro ⟨u, hu, hm⟩
      refine ⟨u, (hex u).mpr hu, ?_⟩
      rwa [hy', hy]

/-! ## Aggregates with faithful functions -/

/-- An aggregate `t` allows with functions `I` is one it allows with Lean's, where the
grouping expressions and the measures' expressions give Lean's values on the input. -/
theorem aggAllowedP_evalI {t : ProfileTable} {I : Impl} {gs : List Expr} {ms : List Measure}
    {rows o : Relation}
    (h : ∀ row ∈ rows, ∀ e ∈ gs ++ ms.flatMap Measure.exprs, e.eval row I = e.eval row)
    (ha : aggAllowedP t I gs ms rows o) : aggAllowedP t Impl.lean gs ms rows o := by
  have hk : ∀ row ∈ rows, groupKey gs row I = groupKey gs row := fun row hr =>
    List.map_congr_left fun g hg => h row hr g (List.mem_append_left _ hg)
  have hin : ∀ m ∈ ms, ∀ sub : Relation, (∀ row ∈ sub, row ∈ rows) →
      m.inputs sub I = m.inputs sub := by
    intro m hm sub hsub
    have he : ∀ row ∈ sub, ∀ e ∈ m.exprs, e.eval row I = e.eval row := fun row hr e he =>
      h row (hsub row hr) e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, he⟩))
    have hkept : m.kept sub I = m.kept sub := by
      cases hc : m.filter with
      | none => simp only [Measure.kept, hc]
      | some c =>
        simp only [Measure.kept, hc]
        exact List.filter_congr fun row hr => by
          rw [he row hr c (by simp [Measure.exprs, hc])]
    have hsub' : ∀ row ∈ m.kept sub, row ∈ sub := fun row hr => by
      unfold Measure.kept at hr; split at hr
      · exact hr
      · exact (List.mem_filter.mp hr).1
    simp only [Measure.inputs, hkept]
    rw [List.map_congr_left fun row hr => he row (hsub' row hr) m.arg (by simp [Measure.exprs])]
  have hm : ∀ m ∈ ms, ∀ sub : Relation, (∀ row ∈ sub, row ∈ rows) → ∀ v,
      m.AllowedP t I sub v → m.AllowedP t Impl.lean sub v := by
    intro m hm sub hsub v ⟨s, hp, hs, hf⟩
    refine ⟨s, hp, hs, ?_⟩
    rw [← hin m hm s fun row hr => hsub row (hp.mem_iff.mp hr)]
    exact hf
  unfold aggAllowedP at ha ⊢
  split at ha
  · next hg =>
    obtain ⟨vs, rfl, hv⟩ := ha
    simp only [hg, ite_true]
    exact ⟨vs, rfl, Forall2.weaken (fun m v ⟨hmm, hmv⟩ => hm m hmm rows (fun _ h => h) v hmv)
      (Forall2.withMem hv)⟩
  · next hg =>
    simp only [hg, Bool.false_eq_true, ite_false]
    obtain ⟨ks, hks, hko⟩ := ha
    have hmap : rows.map (fun row => groupKey gs row I) = rows.map (groupKey gs) :=
      List.map_congr_left hk
    have hgr : ∀ k, groupRows gs rows k I = groupRows gs rows k := fun k =>
      List.filter_congr fun row hr => by rw [hk row hr]
    refine ⟨ks, hmap ▸ hks, Forall2.weaken (fun k row ⟨vs, he, hv⟩ => ⟨vs, he, ?_⟩) hko⟩
    rw [← hgr k]
    exact Forall2.weaken (fun m v ⟨hmm, hmv⟩ => hm m hmm _
      (fun _ hr => (List.mem_filter.mp hr).1) v hmv) (Forall2.withMem hv)

end Substrait
