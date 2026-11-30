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

/-! ## Guard elimination over the results a table allows -/

/-- `Rel.looseSub` without `DISTINCT`: on a result a table allows, `DISTINCT` may return a
row's canonical form, which no result of `loose` holds, so the issue analysis does not
cover an expression above it (`Rel.mem_looseI`). -/
def Rel.looseSubI : Rel → Bool
  | .read _ | .values _ _ => true
  | .fetch r _ _ | .window r _ _ _ | .aggregate r _ _ | .filter r _ | .project r _ | .emit r _
  | .orderBy r _ => r.looseSubI
  | .cross a b | .unionAll a b | .join a b .inner _ | .semi a b _ _ => a.looseSubI && b.looseSubI
  | .join a b .left _ => a.looseSubI && b.looseExact && b.looseSubI
  | .unnest _ _ | .distinct _ => false

/-- **A result `t` allows lies in one it allows `loose`.** -/
theorem Rel.sub_looseI {t : ProfileTable} {cat : Catalog} :
    ∀ {r : Rel}, r.looseSubI = true → ∀ {i : Relation}, r.AllowedI t Impl.lean cat i →
      ∃ i', r.loose.AllowedI t Impl.lean cat i' ∧ ∀ row ∈ i, row ∈ i'
  | .read _, _, _, h | .values _ _, _, _, h | .fetch _ _ _, _, _, h
  | .window _ _ _ _, _, _, h | .aggregate _ _ _, _, _, h => ⟨_, h, fun _ hr => hr⟩
  | .unnest _ _, hs, _, _ | .distinct _, hs, _, _ => by simp [looseSubI] at hs
  | .filter r _, hs, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := sub_looseI (r := r) hs hi
    exact ⟨i', hi', fun row hr => hsub row (List.mem_filter.mp hr).1⟩
  | .orderBy r _, hs, _, ⟨i, hi, hp, _⟩ => by
    obtain ⟨i', hi', hsub⟩ := sub_looseI (r := r) hs hi
    exact ⟨i', hi', fun row hr => hsub row (hp.mem_iff.mp hr)⟩
  | .project r es, hs, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := sub_looseI (r := r) hs hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨x, hsub x hx, rfl⟩
  | .emit r m, hs, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := sub_looseI (r := r) hs hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨x, hsub x hx, rfl⟩
  | .semi a _ _ _, hs, _, ⟨x, _, hx, _, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    obtain ⟨x', hx', hsub⟩ := sub_looseI hs.1 hx
    exact ⟨x', hx', fun row hr => hsub row (List.mem_filter.mp (hp.mem_iff.mp hr)).1⟩
  | .cross a b, hs, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    obtain ⟨x', hx', hsx⟩ := sub_looseI hs.1 hx
    obtain ⟨y', hy', hsy⟩ := sub_looseI hs.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row hr => ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp (hp.mem_iff.mp hr)
    exact mem_crossRows.mpr ⟨u, hsx u hu, v, hsy v hv, rfl⟩
  | .join a b .inner _, hs, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    obtain ⟨x', hx', hsx⟩ := sub_looseI hs.1 hx
    obtain ⟨y', hy', hsy⟩ := sub_looseI hs.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row hr => ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp (List.mem_filter.mp (hp.mem_iff.mp hr)).1
    exact mem_crossRows.mpr ⟨u, hsx u hu, v, hsy v hv, rfl⟩
  | .unionAll a b, hs, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    obtain ⟨x', hx', hsx⟩ := sub_looseI hs.1 hx
    obtain ⟨y', hy', hsy⟩ := sub_looseI hs.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row hr => ?_⟩
    rcases List.mem_append.mp (hp.mem_iff.mp hr) with h | h
    · exact List.mem_append_left _ (hsx row h)
    · exact List.mem_append_right _ (hsy row h)
  | .join a b .left on, hs, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    obtain ⟨x', hx', hsx⟩ := sub_looseI hs.1.1 hx
    obtain ⟨y', hy', hey⟩ := looseExact_memI hs.1.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row hr => ?_⟩
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hr)
    refine List.mem_flatMap.mpr ⟨u, hsx u hu, ?_⟩
    rw [loose_arity]
    rw [mem_leftJoinRow] at h ⊢
    rcases h with ⟨z, hz, ht, rfl⟩ | ⟨hn, rfl⟩
    · exact .inl ⟨z, (hey z).mpr hz, ht, rfl⟩
    · exact .inr ⟨fun z hz => hn z ((hey z).mp hz), rfl⟩


theorem Rel.sub_looseI_if {t : ProfileTable} {cat : Catalog} {r : Rel} (hs : r.looseSubI = true)
    (u : Bool) {i : Relation} (hi : r.AllowedI t Impl.lean cat i) :
    ∃ i', (if u then r.loose else r).AllowedI t Impl.lean cat i' ∧ ∀ row ∈ i, row ∈ i' := by
  cases u
  · exact ⟨i, hi, fun _ h => h⟩
  · exact sub_looseI hs hi

/-- **Guard elimination over a table's results**: where every issue that can happen on a
result `t` allows (`Rel.HasIssueAllI`) is assumed, a result `t` allows with faithful
functions `I` is one it allows with Lean's. The results are the same relation: the
functions agree on every row they run on. -/
theorem Rel.AllowedI.evalI {t : ProfileTable} {I : Impl} (hI : I.Faithful) {cat : Catalog} :
    ∀ {u : Bool} {r : Rel}, r.looseSubI = true →
      (∀ p, r.HasIssueAllI t cat u p → p.1.assumed = true) →
      ∀ {out : Relation}, r.AllowedI t I cat out → r.AllowedI t Impl.lean cat out
  | _, .read _, _, _, _, h | _, .values _ _, _, _, _, h => h
  | _, .unnest _ _, hs, _, _, _ | _, .distinct _, hs, _, _, _ => by simp [looseSubI] at hs
  | _, .filter r c, hs, h, _, ⟨i, hi, rfl⟩ => by
    have hi' := AllowedI.evalI hI (u := true) (r := r) hs (fun p hp => h p (.inl hp)) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI (r := r) hs hi'
    refine ⟨i, hi', List.filter_congr fun row hr => ?_⟩
    rw [Expr.evalI_eq_of hI fun p hp => h p (.inr (.inl ⟨i', hl, row, hsub row hr, hp⟩))]
  | u, .project r es, hs, h, _, ⟨i, hi, rfl⟩ => by
    have hi' := AllowedI.evalI hI (u := u) (r := r) hs (fun p hp => h p (.inl hp)) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI_if (r := r) hs u hi'
    refine ⟨i, hi', List.map_congr_left fun row hr => congrArg (row ++ ·) (List.map_congr_left
      fun e he => ?_)⟩
    exact Expr.evalI_eq_of hI fun p hp => h p (.inr (.inl ⟨i', hl, row, hsub row hr, e, he, hp⟩))
  | u, .emit r _, hs, h, _, ⟨i, hi, rfl⟩ => ⟨i, AllowedI.evalI hI (u := u) (r := r) hs h hi, rfl⟩
  | u, .fetch r _ _, hs, h, _, ⟨i, hi, ho⟩ => ⟨i, AllowedI.evalI hI (u := u) (r := r) hs h hi, ho⟩
  | u, .orderBy r _, hs, h, _, ⟨i, hi, hp, hso⟩ =>
    ⟨i, AllowedI.evalI hI (u := u) (r := r) hs h hi, hp, hso⟩
  | u, .window r _ _ _, hs, h, _, ⟨i, hi, rest⟩ =>
    ⟨i, AllowedI.evalI hI (u := u) (r := r) hs (fun p hp => h p (.inl hp)) hi, rest⟩
  | u, .cross a b, hs, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    exact ⟨x, y, AllowedI.evalI hI (u := u) hs.1 (fun p hp => h p (.inl hp)) hx,
      AllowedI.evalI hI (u := u) hs.2 (fun p hp => h p (.inr hp)) hy, hp⟩
  | u, .unionAll a b, hs, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    exact ⟨x, y, AllowedI.evalI hI (u := u) hs.1 (fun p hp => h p (.inl hp)) hx,
      AllowedI.evalI hI (u := u) hs.2 (fun p hp => h p (.inr hp)) hy, hp⟩
  | _, .join a b .inner on, hs, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hx' := AllowedI.evalI hI (u := true) hs.1 (fun p hp => h p (.inl hp)) hx
    have hy' := AllowedI.evalI hI (u := true) hs.2 (fun p hp => h p (.inr (.inl hp))) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1 hx'
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hy'
    refine ⟨x, y, hx', hy', ?_⟩
    have heq : (crossRows x y).filter (fun row => (on.eval row I).isTrue) =
        (crossRows x y).filter (fun row => (on.eval row).isTrue) :=
      List.filter_congr fun row hr => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp hr
        rw [Expr.evalI_eq_of hI fun p hp =>
          h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))]
    rw [heq] at hp
    exact hp
  | _, .join a b .left on, hs, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hx' := AllowedI.evalI hI (u := true) hs.1.1 (fun p hp => h p (.inl hp)) hx
    have hy' := AllowedI.evalI hI (u := true) hs.2 (fun p hp => h p (.inr (.inl hp))) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1.1 hx'
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hy'
    refine ⟨x, y, hx', hy', ?_⟩
    have heq : (x.flatMap fun row => leftJoinRow on (b.arity cat) y row I) =
        x.flatMap fun row => leftJoinRow on (b.arity cat) y row :=
      flatMap_congr fun u hu => leftJoinRowI_eq fun v hv => Expr.evalI_eq_of hI fun p hp =>
        h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))
    rw [heq] at hp
    exact hp
  | _, .semi a b anti on, hs, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hx' := AllowedI.evalI hI (u := true) hs.1 (fun p hp => h p (.inl hp)) hx
    have hy' := AllowedI.evalI hI (u := true) hs.2 (fun p hp => h p (.inr (.inl hp))) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1 hx'
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hy'
    refine ⟨x, y, hx', hy', ?_⟩
    have heq : (x.filter fun row => hasMatch on y row I != anti) =
        x.filter fun row => hasMatch on y row != anti :=
      List.filter_congr fun u hu => by
        rw [hasMatchI_eq fun v hv => Expr.evalI_eq_of hI fun p hp =>
          h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))]
    rw [heq] at hp
    exact hp
  | u, .aggregate r gs ms, hs, h, _, ⟨i, hi, o, hp, ho⟩ => by
    have hi' := AllowedI.evalI hI (u := u) (r := r) hs (fun p hp => h p (.inl hp)) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI_if (r := r) hs u hi'
    exact ⟨i, hi', o, hp, aggAllowedP_evalI (fun row hr e he =>
      Expr.evalI_eq_of hI fun p hp => h p (.inr (.inl ⟨i', hl, row, hsub row hr, e, he, hp⟩))) ho⟩


/-- **Guard elimination from contracts, on an approximate table** (#2539 C2): where the issue
analysis over `t`'s results (`Rel.mayIssuesA … true`) reports only assumed issues, on a
catalog that meets the preconditions and the size hypothesis on those results, every
result `t` allows the plan with faithful functions is one it allows with Lean's. -/
theorem Rel.AllowedI.guardFree {t : ProfileTable} (hap : t.Approx) {cat : Catalog} (hcat : cat.WF)
    {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI t cat) {r : Rel} (hwf : r.WF cat) (hsm : r.SmallAllI t cat)
    (hs : r.looseSubI = true) (hm : (r.mayIssuesA cat A F T true false).all (·.1.assumed) = true)
    {I : Impl} (hI : I.Faithful) {out : Relation} (h : r.AllowedI t I cat out) :
    r.AllowedI t Impl.lean cat out :=
  Rel.AllowedI.evalI hI (u := false) hs (fun p hp => by
    have := List.all_eq_true.mp hm p (Rel.mayIssuesA_sound hap hcat hA hF hT hwf hsm p hp)
    simpa using this) h

end Substrait
