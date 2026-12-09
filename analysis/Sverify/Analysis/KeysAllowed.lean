import Sverify.Analysis.Keys
import Sverify.Analysis.Contracts.AllowedSound

/-!
# Derived keys over every result the reference allows (M3, ruling 382)

`Rel.keysFds_sound_all` proves the derived keys and dependencies on every order
(`Rel.OrderAllowed`). `Rel.Allowed` differs from it at an aggregate's open
measures only, and a key there reads the group's columns, never a measure's
value (`aggAllowed_key`, `aggAllowed_source`), so the same induction proves them
on every allowed result, reading the analysis without window keys through
`Rel.aeval_sound_allowed`.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- Every row of an allowed result has the plan's arity. -/
theorem Rel.allowed_arity {cat : Catalog} (hcat : cat.WF) {r : Rel} (hwf : r.WF cat)
    {out : Relation} (h : r.Allowed cat out) : ∀ row ∈ out, row.length = r.arity cat :=
  Rel.AllowedI.arity hcat hwf h.toI

/-- An aggregate's group columns are a key of every allowed output. -/
theorem aggAllowed_key {gs : List Expr} {ms : List Measure} {rows out : Relation}
    (h : aggAllowed gs ms rows out) : KeyOn (List.range gs.length) out := by
  unfold aggAllowed at h
  split at h
  · obtain ⟨_, rfl, _⟩ := h; exact List.pairwise_singleton _ _
  · have hmap : ∀ {ks : List Row} {out : Relation}, (∀ k ∈ ks, k.length = gs.length) →
        Forall2 (fun k row => ∃ vs, row = k ++ vs ∧
          Forall2 (fun m v => m.Allowed (groupRows gs rows k) v) ms vs) ks out →
        out.map (keyOf (List.range gs.length)) = ks.map Row.canon := by
      intro ks out hl h
      induction h with
      | nil => rfl
      | cons hk _ ih =>
        obtain ⟨vs, rfl, _⟩ := hk
        have hlk := hl _ (List.mem_cons_self ..)
        rw [List.map_cons, List.map_cons, ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]
        simp only [List.cons.injEq, and_true]
        rw [← hlk]; exact keyOf_range_append
    obtain ⟨ks, hks, h⟩ := h
    have hl : ∀ k ∈ ks, k.length = gs.length := fun k hk => by
      obtain ⟨_, hy, he⟩ := hks.class_mem hk
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [Row.length_of_canon he]; simp [groupKey]
    unfold KeyOn
    rw [← List.pairwise_map, hmap hl h, List.pairwise_map]
    exact hks.1

/-- Each row of an allowed aggregate with groups agrees with an input row on every
plain grouping column, at its group position, up to `canonV`. -/
theorem aggAllowed_source {gs : List Expr} {ms : List Measure} {rows out : Relation}
    (hg : gs.isEmpty = false) (h : aggAllowed gs ms rows out) :
    ∀ o ∈ out, ∃ x ∈ rows, ∀ {c q : Nat}, gs[q]? = some (.field c) →
      (o.getD q .null).canonV = (x.getD c .null).canonV := by
  unfold aggAllowed at h
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ks, hks, hf⟩ := h
  intro o ho
  obtain ⟨k, hk, vs, rfl, -⟩ := hf.mem_right ho
  obtain ⟨g, hg', he⟩ := hks.class_mem hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg'
  refine ⟨x, hx, fun {c q} hq => ?_⟩
  have hql : q < gs.length := by
    rcases (List.getElem?_eq_some_iff.mp hq) with ⟨hl, _⟩; exact hl
  have hlen : k.length = gs.length := by
    simpa [groupKey] using Row.length_of_canon he
  rw [getD_append_left' (hlen ▸ hql), getD_canonV_of_canon he q]
  simp [groupKey, List.getD_eq_getElem?_getD, List.getElem?_map, hq, Expr.eval]

/-- **Derived range conditions hold on every allowed result.** -/
theorem Rel.ranges_sound_allowed {cat : Catalog} (hcat : cat.WF) {K : TableCond} (hK : K.Hold cat) :
    ∀ {r : Rel}, r.WF cat → ∀ c ∈ r.ranges cat K, ∀ {out : Relation},
      r.Allowed cat out → RangeOn c out
  | .read t, _, c, hc, _, h => (hK.ranges t c hc).perm h
  | .filter r _, hwf, c, hc, _, ⟨i, hi, rfl⟩ =>
      (Rel.ranges_sound_allowed hcat hK hwf.1 c hc hi).sublist List.filter_sublist
  | .orderBy r _, hwf, c, hc, _, ⟨i, hi, h, _⟩ =>
      (Rel.ranges_sound_allowed hcat hK hwf.1 c hc hi).perm h
  | .project r es, hwf, c, hc, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.ranges, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc, hr⟩ := hc
      exact (Rel.ranges_sound_allowed hcat hK hwf.1 c hc hi).append
        (f := fun row => row ++ es.map (·.eval row)) (fun x _ => ⟨_, rfl⟩)
        (fun x hx j hj => (allowed_arity hcat hwf.1 hi x hx) ▸ hr j hj)
  | .emit r m, hwf, c, hc, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.ranges, List.mem_filterMap] at hc
      obtain ⟨c₀, hc₀, he⟩ := hc
      exact (Rel.ranges_sound_allowed hcat hK hwf.1 c₀ hc₀ hi).emit he
  | .values .., _, c, hc, _, _ | .cross .., _, c, hc, _, _ | .join .., _, c, hc, _, _
  | .fetch .., _, c, hc, _, _ | .unionAll .., _, c, hc, _, _ | .window .., _, c, hc, _, _
  | .semi .., _, c, hc, _, _ | .distinct .., _, c, hc, _, _ | .aggregate .., _, c, hc, _, _
  | .unnest .., _, c, hc, _, _ => by simp [Rel.ranges] at hc

/-- **Derived keys and dependencies hold on every allowed result.** -/
theorem Rel.keysFds_sound_allowed {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) :
    ∀ {r : Rel}, r.WF cat → ∀ {out : Relation}, r.Allowed cat out →
      (∀ k ∈ r.keys cat A F K, KeyOn k out) ∧ FDsOn (r.fds cat A F K) out
  | .read t, _, _, h => by
      simp only [Rel.keys, Rel.fds]
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact keyFds_sound fun k hk => (hK.keys t k hk).perm h.symm fun h => Ne.symm h
      exact (hK.keys t k hk).perm h.symm fun h => Ne.symm h
  | .values _ rows, _, _, h => by
      simp only [Rel.keys, Rel.fds]
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact FDsOn.nil
      split at hk
      · simp only [List.mem_singleton] at hk
        subst hk
        exact KeyOn.of_length_le_one (h.length_eq ▸ ‹_›)
      · simp at hk
  | .filter r c, hwf, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact (ih.2.of_subset fun x hx => (List.mem_filter.mp hx).1).append
          (eqFds_sound fun x hx => (List.mem_filter.mp hx).2)
      simp only [mem_dedup, List.mem_flatMap, List.mem_map] at hk
      obtain ⟨_, ⟨k₀, hk₀, rfl⟩, hv⟩ := hk
      refine KeyOn.eqVariants ?_ (fun x hx => by
        simp only [List.mem_filter] at hx; exact hx.2) hv
      have := (keysFds_sound_allowed hcat hA hF hK hwf.1 hi).1 k₀ hk₀
      unfold KeyOn at *
      rw [List.pairwise_filter]
      refine this.imp fun {x y} hne hx hy heq => hne ?_
      have hp := Expr.pinned_sound hx hy
      simp only [keyOf, List.map_inj_left, List.mem_filter, Bool.not_eq_true'] at heq ⊢
      intro i hi
      by_cases h : i ∈ c.pinned
      · exact hp i h
      · exact heq i ⟨hi, by simpa using h⟩
  | .project r es, hwf, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact ((FDsOn.append_left (fun o ho => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
            exact ⟨x, hx, _, rfl, allowed_arity hcat hwf.1 hi x hx⟩) ih.2).append
          (copyFds_sound (allowed_arity hcat hwf.1 hi))).append
          (copiedFds_sound (allowed_arity hcat hwf.1 hi) ih.2)
      simp only [List.mem_flatMap, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq] at hk
      obtain ⟨k₀, ⟨hk₀, hr⟩, hv⟩ := hk
      have := (keysFds_sound_allowed hcat hA hF hK hwf.1 hi).1 k₀ hk₀
      unfold KeyOn at *
      rw [List.pairwise_map]
      refine this.imp_of_mem fun {x y} hx hy hne heq => hne ?_
      refine variants_inj (fun c hc p hp he => ?_) hv heq
      rcases List.mem_append.mp hp with hp | hp
      · rwa [copyCols_getD (allowed_arity hcat hwf.1 hi _ hx) (hr c hc) hp,
          copyCols_getD (allowed_arity hcat hwf.1 hi _ hy) (hr c hc) hp] at he
      · exact linCols_inj (allowed_arity hcat hwf.1 hi _ hx)
          (allowed_arity hcat hwf.1 hi _ hy)
          (aeval_sound_allowed hcat hA hF hwf.1 hi _ hx)
          (aeval_sound_allowed hcat hA hF hwf.1 hi _ hy) hp he
  | .emit r m, hwf, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact FDsOn.emit ih.2
      simp only [List.mem_filterMap] at hk
      obtain ⟨k₀, hk₀, he⟩ := hk
      have := (keysFds_sound_allowed hcat hA hF hK hwf.1 hi).1 k₀ hk₀
      unfold KeyOn at *
      rw [List.pairwise_map]
      refine this.imp fun hne heq => hne ?_
      rwa [emitKey_keyOf he, emitKey_keyOf he] at heq
  | .cross a b, hwf, _, ⟨x, y, hx, hy, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      have iha := keysFds_sound_allowed hcat hA hF hK (r := a) hwf.1 hx
      have ihb := keysFds_sound_allowed hcat hA hF hK (r := b) hwf.2 hy
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        refine normFds_sound (FDsOn.of_subset (fun o ho => h.subset ho) ?_)
        exact (FDsOn.append_left (fun o ho => by
            obtain ⟨u, hu, v, _, rfl⟩ := mem_crossRows.mp ho
            exact ⟨u, hu, v, rfl, allowed_arity hcat hwf.1 hx u hu⟩)
            (iha.2.append (keyFds_sound iha.1))).append
          (FDsOn.append_right (fun o ho => by
            obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp ho
            exact ⟨u, v, hv, rfl, allowed_arity hcat hwf.1 hx u hu⟩)
            (ihb.2.append (keyFds_sound ihb.1)))
      simp only [crossKeys, List.mem_flatMap, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, List.mem_map] at hk
      obtain ⟨ka, ⟨hka, hkr⟩, kb, hkb, rfl⟩ := hk
      exact (crossRows_key (allowed_arity hcat hwf.1 hx) hkr
        ((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 ka hka)
        ((keysFds_sound_allowed hcat hA hF hK hwf.2 hy).1 kb hkb)).perm h.symm fun h => Ne.symm h
  | .join a b .inner on, hwf, _, ⟨x, y, hx, hy, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      have iha := keysFds_sound_allowed hcat hA hF hK (r := a) hwf.1 hx
      have ihb := keysFds_sound_allowed hcat hA hF hK (r := b) hwf.2.1 hy
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        refine normFds_sound (FDsOn.of_subset (fun o ho => h.subset ho) ?_)
        refine FDsOn.append (FDsOn.of_subset (fun o ho => (List.mem_filter.mp ho).1) ?_)
          (eqFds_sound fun o ho => (List.mem_filter.mp ho).2)
        exact (FDsOn.append_left (fun o ho => by
            obtain ⟨u, hu, v, _, rfl⟩ := mem_crossRows.mp ho
            exact ⟨u, hu, v, rfl, allowed_arity hcat hwf.1 hx u hu⟩)
            (iha.2.append (keyFds_sound iha.1))).append
          (FDsOn.append_right (fun o ho => by
            obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp ho
            exact ⟨u, v, hv, rfl, allowed_arity hcat hwf.1 hx u hu⟩)
            (ihb.2.append (keyFds_sound ihb.1)))
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      case inr =>
        unfold rangedKeys at hk
        split at hk
        · rename_i hr
          simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hk
          obtain ⟨hka, hkr⟩ := hk
          obtain ⟨c, hc, hj⟩ := List.any_eq_true.1 hr
          have hB := Rel.ranges_sound_allowed hcat hK hwf.2.1 c hc hy
          have hA' := allowed_arity hcat hwf.1 hx
          refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
          show KeyOn _ _
          simp only [crossRows, List.filter_flatMap]
          exact flatMap_key_le_one ((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 k hka)
            (fun u hu r hr => by
              simp only [List.mem_filter, List.mem_map] at hr
              obtain ⟨⟨v, _, rfl⟩, _⟩ := hr
              exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc)
            (fun u hu => partners_le_one_range (hA' u hu) hB hj)
        · simp at hk
      simp only [joinEqKeys, mem_dedup, List.mem_flatMap] at hk
      obtain ⟨k₁, hk₁, hv⟩ := hk
      refine KeyOn.eqVariants ?_ (fun u hu => by
        have := h.subset hu
        simp only [List.mem_filter] at this; exact this.2) hv
      simp only [joinKeys, List.mem_flatMap, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, List.mem_map] at hk₁
      obtain ⟨ka, ⟨hka, hkr⟩, kb, hkb, rfl⟩ := hk₁
      have hA' := allowed_arity hcat hwf.1 hx
      refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
      show KeyOn _ _
      simp only [crossRows, List.filter_flatMap]
      exact flatMap_key ((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 ka hka)
        (fun u hu r hr => by
          simp only [List.mem_filter, List.mem_map] at hr
          obtain ⟨⟨v, _, rfl⟩, _⟩ := hr
          exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc)
        (fun u hu => match_block (hA' u hu) ((keysFds_sound_allowed hcat hA hF hK hwf.2.1 hy).1 kb hkb))
  | .join a b .left on, hwf, _, ⟨x, y, hx, hy, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      have iha := keysFds_sound_allowed hcat hA hF hK (r := a) hwf.1 hx
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        refine normFds_sound (FDsOn.of_subset (fun o ho => h.subset ho) ?_)
        refine FDsOn.append_left (fun o ho => ?_) (iha.2.append (keyFds_sound iha.1))
        obtain ⟨u, hu, ho⟩ := List.mem_flatMap.mp ho
        refine ⟨u, hu, ?_⟩
        unfold leftJoinRow at ho
        simp only [] at ho
        split at ho
        · exact ⟨_, List.mem_singleton.mp ho, allowed_arity hcat hwf.1 hx u hu⟩
        · obtain ⟨⟨v, _, rfl⟩, _⟩ := by simpa only [List.mem_filter, List.mem_map] using ho
          exact ⟨v, rfl, allowed_arity hcat hwf.1 hx u hu⟩
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      case inr =>
        unfold rangedKeys at hk
        split at hk
        · rename_i hr
          simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hk
          obtain ⟨hka, hkr⟩ := hk
          obtain ⟨c, hc, hj⟩ := List.any_eq_true.1 hr
          have hB := Rel.ranges_sound_allowed hcat hK hwf.2.1 c hc hy
          have hA' := allowed_arity hcat hwf.1 hx
          refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
          show KeyOn _ _
          refine flatMap_key_le_one ((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 k hka)
            (fun u hu r hr => ?_) (fun u hu => ?_)
          · unfold leftJoinRow at hr
            simp only [] at hr
            split at hr
            · simp only [List.mem_singleton] at hr; subst hr
              exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc
            · simp only [List.mem_filter, List.mem_map] at hr
              obtain ⟨⟨v, _, rfl⟩, _⟩ := hr
              exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc
          · unfold leftJoinRow
            simp only []
            split
            · simp
            · exact partners_le_one_range (hA' u hu) hB hj
        · simp at hk
      simp only [joinEqKeys, joinKeys, List.mem_flatMap, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, List.mem_map] at hk
      obtain ⟨ka, ⟨hka, hkr⟩, kb, hkb, rfl⟩ := hk
      have hA' := allowed_arity hcat hwf.1 hx
      refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
      show KeyOn _ _
      refine flatMap_key ((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 ka hka) (fun u hu r hr => ?_)
        (fun u hu => ?_)
      · unfold leftJoinRow at hr
        simp only [] at hr
        split at hr
        · simp only [List.mem_singleton] at hr; subst hr
          exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc
        · simp only [List.mem_filter, List.mem_map] at hr
          obtain ⟨⟨v, _, rfl⟩, _⟩ := hr
          exact keyOf_append_left fun c hc => hA' u hu ▸ hkr c hc
      · unfold leftJoinRow
        simp only []
        split
        · exact List.pairwise_singleton _ _
        · exact match_block (hA' u hu) ((keysFds_sound_allowed hcat hA hF hK hwf.2.1 hy).1 kb hkb)
  | .fetch r _ cnt, hwf, _, ⟨i, hi, rfl⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        cases cnt with
        | none => exact ih.2.of_subset fun x hx => (List.drop_sublist _ _).subset hx
        | some _ => exact ih.2.of_subset fun x hx =>
            ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hx
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      · split at hk
        · simp only [List.mem_singleton] at hk
          subst hk
          obtain ⟨n, rfl, hn⟩ : ∃ n, cnt = some n ∧ n ≤ 1 := by
            cases cnt <;> simp_all
          exact KeyOn.of_length_le_one (Nat.le_trans (List.length_take_le _ _) hn)
        · simp at hk
      have := (keysFds_sound_allowed hcat hA hF hK (r := r) hwf hi).1 k hk
      cases cnt with
      | none => exact this.sublist (List.drop_sublist _ _)
      | some _ => exact this.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  | .unionAll a b, hwf, _, ⟨x, y, hx, hy, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact FDsOn.nil
      simp only [unionKeys] at hk
      split at hk
      · rename_i c hc
        have hdis := List.find?_some hc
        obtain ⟨ka, hka, kb, hkb, rfl⟩ : ∃ ka ∈ a.keys cat A F K, ∃ kb ∈ b.keys cat A F K,
            k = ka ++ kb ++ [c] := by
          have := List.mem_of_mem_take hk
          simp only [List.mem_flatMap, List.mem_map] at this
          obtain ⟨ka, hka, kb, hkb, rfl⟩ := this
          exact ⟨ka, hka, kb, hkb, rfl⟩
        refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
        show KeyOn _ _
        unfold KeyOn
        rw [List.pairwise_append]
        refine ⟨((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 ka hka).superset (by simp_all),
          ((keysFds_sound_allowed hcat hA hF hK hwf.2.1 hy).1 kb hkb).superset (by simp_all), ?_⟩
        intro u hu v hv heq
        have hum := aeval_sound_allowed hcat hA hF hwf.1 hx u hu c
        have hvm := aeval_sound_allowed hcat hA hF hwf.2.1 hy v hv c
        simp only [keyOf, List.map_inj_left] at heq
        exact AVal.disjoint_ne hdis hum (AVal.mem_of_canonV_eq (heq c (by simp)) hvm) rfl
      · simp at hk
  | .semi a _ _ _, hwf, _, ⟨x, _, hx, _, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      have iha := keysFds_sound_allowed hcat hA hF hK (r := a) hwf.1 hx
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact iha.2.of_subset fun o ho => (List.mem_filter.mp (h.subset ho)).1
      exact (((keysFds_sound_allowed hcat hA hF hK hwf.1 hx).1 k hk).sublist List.filter_sublist).perm h.symm
        fun h => Ne.symm h
  | .orderBy r _, hwf, _, ⟨i, hi, h, _⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact ih.2.of_subset fun x hx => h.subset hx
      exact ((keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi).1 k hk).perm h.symm fun h => Ne.symm h
  | .unnest r c, _, _, _ => by
      simp only [Rel.keys, Rel.fds]
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        exact FDsOn.nil
      simp at hk
  | .distinct r, hwf, _, ⟨i, hi, d, hd, h⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        intro fd hfd
        refine FDOn.transfer (fun o ho => ?_) (ih.2 fd hfd)
        obtain ⟨x', hx', e⟩ := hd.class_mem (h.subset ho)
        exact ⟨x', hx', keyOf_eq_of_canon e, keyOf_eq_of_canon e⟩
      refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · refine hd.1.imp_of_mem fun hx hy hne => ?_
        obtain ⟨x', hx', ex⟩ := hd.class_mem hx
        obtain ⟨y', hy', ey⟩ := hd.class_mem hy
        rw [keyOf_range ((Row.length_of_canon ex).trans (allowed_arity hcat (r := r) hwf hi _ hx')),
          keyOf_range ((Row.length_of_canon ey).trans (allowed_arity hcat (r := r) hwf hi _ hy'))]
        exact hne
      · -- Each row of `d` is in the class of a row of `i`, a different one for each.
        have hi' := (keysFds_sound_allowed hcat hA hF hK (r := r) hwf hi).1 k hk
        refine hd.1.imp_of_mem fun hx hy hne => ?_
        obtain ⟨x', hx', ex⟩ := hd.class_mem hx
        obtain ⟨y', hy', ey⟩ := hd.class_mem hy
        rw [keyOf_eq_of_canon ex, keyOf_eq_of_canon ey]
        exact pairwise_of_mem (fun h e => h e.symm) hi' hx' hy' fun e => hne (by rw [ex, ey, e])
  | .aggregate r gs ms, hwf, _, ⟨i, hi, o, h, ho⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        refine FDsOn.append (keyFds_sound fun k hk => ?_) ?_
        · simp only [List.mem_singleton] at hk
          subst hk
          exact (aggAllowed_key ho).perm h.symm fun h => Ne.symm h
        · split
          · exact FDsOn.nil
          · rename_i hg
            exact normFds_sound (FDsOn.agg (fun o' ho' => aggAllowed_source (by simpa using hg) ho o'
              (h.subset ho')) (ih.2.append (keyFds_sound ih.1)))
      simp only [List.mem_singleton] at hk
      subst hk
      exact (aggAllowed_key ho).perm h.symm fun h => Ne.symm h
  | .window r part sort fns, hwf, _, ⟨i, hi, s, hp, hs, o, h, ho⟩ => by
      simp only [Rel.keys, Rel.fds]
      have ih := keysFds_sound_allowed hcat hA hF hK (r := r) hwf.1 hi
      refine ⟨closeKeys_sound (fun k hk => ?_) ?hf, ?hf⟩
      case hf =>
        simp only [Rel.fdsNode]
        refine FDsOn.of_subset (fun o' ho' => h.subset ho') (FDsOn.append_left (fun o' ho' => ?_) ih.2)
        obtain ⟨_, x, _, vs, hs', rfl, -⟩ := mem_windowRowsWith ho ho'
        have hx : x ∈ i := hp.mem_iff.mp (by rw [List.nil_append] at hs'; simp [hs'])
        exact ⟨x, hx, vs, rfl, allowed_arity hcat hwf.1 hi x hx⟩
      refine List.Pairwise.perm ?_ h.symm fun h => Ne.symm h
      -- Keys compare classes (`keyOf`): the reference's rows key as `windowRows`'s.
      suffices hw : KeyOn k (windowRows part fns [] s) by
        have := List.pairwise_map.mpr hw
        rw [← windowRowsA_map_canon ho (keyOf k) fun _ _ => keyOf_eq_of_canon] at this
        exact List.pairwise_map.mp this
      have harity : ∀ x ∈ s, x.length = r.arity cat :=
        fun x hx => allowed_arity hcat hwf.1 hi x (hp.mem_iff.mp hx)
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      rotate_left
      · simp only [windowKeys, List.mem_filterMap] at hk
        obtain ⟨⟨f, t⟩, hft, hk⟩ := hk
        split at hk
        · rename_i hf
          subst hf
          simp only [Option.some.injEq] at hk
          subst hk
          exact windowRows_rowNumber_key hwf.2.1 (List.mem_zipIdx_iff_getElem?.mp hft) harity
        · simp at hk
      simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hk
      have hks : KeyOn k s :=
        ((keysFds_sound_allowed hcat hA hF hK hwf.1 hi).1 k hk.1).perm hp.symm fun h => Ne.symm h
      have hmap : (windowRows part fns [] s).map (keyOf k) = s.map (keyOf k) := by
        have ht := windowRows_take (part := part) (fns := fns) (pre := []) (n := r.arity cat)
          (l := s) harity
        conv => rhs; rw [← ht]
        rw [List.map_map]
        exact List.map_congr_left fun row _ => (keyOf_take hk.2).symm
      have h1 : List.Pairwise (· ≠ ·) (s.map (keyOf k)) := List.pairwise_map.mpr hks
      rw [← hmap] at h1
      exact List.pairwise_map.mp h1

/-- **Derived keys hold on every allowed result.** -/
theorem Rel.keys_sound_allowed {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) :
    ∀ {r : Rel}, r.WF cat → ∀ k ∈ r.keys cat A F K, ∀ {out : Relation}, r.Allowed cat out →
      KeyOn k out :=
  fun hwf k hk _ ho => (Rel.keysFds_sound_allowed hcat hA hF hK hwf ho).1 k hk

/-- The window-key oracle of `ContractCheck` holds on every result the reference
allows. -/
theorem Rel.keyedWindows_soundAllI {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) : (Rel.keyedWindows cat A F K).SoundAllI Profile.reference.table cat := by
  intro r part sort h hwf i hi
  obtain ⟨k, hk, hsub⟩ := List.any_eq_true.mp h
  simp only [List.all_eq_true, decide_eq_true_eq] at hsub
  exact (keys_sound_allowed hcat hA hF hK hwf k hk ((Rel.allowedI_reference cat r i).mp hi)).superset hsub

/-- **The analysis with window keys describes every row of every allowed
result.** -/
theorem Rel.aeval_sound_allowedKeyed {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) {r : Rel} (hwf : r.WF cat) {out : Relation} (h : r.Allowed cat out) :
    ∀ row ∈ out, EnvMem (r.aeval cat A F (Rel.keyedWindows cat A F K)) row :=
  Rel.aeval_sound_allowedSz hcat hA hF (Rel.keyedWindows_soundAllI hcat hA hF hK) (sz := false)
    hwf nofun h

end Substrait
