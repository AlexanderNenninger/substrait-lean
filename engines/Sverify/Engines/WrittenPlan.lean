import Sverify.Engines.RelShims
import Sverify.Engines.AggShims
import Sverify.Engines.ApproxBases
import Sverify.Engines.LoweredGuards

/-!
# The plan an engine runs, back to the plan (#2539 C2b)

The checker writes an engine's plan as `(r.aggShims t cat).writeSorts`
(`--write-engine`): the aggregate shims of the engine's table `t`, then every
sort key's NULL placement stated. `Rel.AllowedI.written` peels both: a result
`t` allows for the written plan, with functions within `t`, is one
`(t.refSorts).refAt aggShimOptions` allows for the plan, the engine's table
with the reference's behaviour at the sort options and the shims' options.

Two steps make the peeling compose: the functions within `t` are within
`t.refSorts` (`Impl.Within.refSorts`, no function's group reads a sort option),
and the shims written for `t.refSorts` are those written for `t`
(`Rel.aggShims_refSorts`, the kinds read no sort option).
-/

namespace Substrait
open Functions
variable [Boxes.Ambient]

/-! ## Functions within a table with some options at the reference's -/

/-- A call is no extra of `t.refAt os` beyond `t`'s, where no option of `os`
its group lists is in scope for it. -/
theorem CallExtra.refAt_of {t : ProfileTable} {os : List String} {c : Ctor} {args : List Value}
    (h : ∀ r, rowOf c = some r → ∀ gos, groups.lookup r.group = some gos →
      ∀ o ∈ gos, o ∈ os → optionScope o c args = false) :
    CallExtra t c args → CallExtra (t.refAt os) c args := by
  rintro ⟨r, hr, gos, hgos, o, ho, hi, ⟨b, hb, hn⟩, hs⟩
  have hno : o ∉ os := fun hm => by simp [h r hr gos hgos o ho hm] at hs
  exact ⟨r, hr, gos, hgos, o, ho, hi, ⟨b, by rwa [ProfileTable.refAt_allows_of_not_mem hno], hn⟩, hs⟩

/-- **Functions within `t` are within `t.refAt os`**, where no option of
`os` a call's group lists is in scope for the call. -/
theorem Impl.Within.refAt_of {t : ProfileTable} {I : Impl} {os : List String}
    (h : ∀ c args, (∀ f, c ≠ .agg f) → ∀ r, rowOf c = some r → ∀ gos,
      groups.lookup r.group = some gos → ∀ o ∈ gos, o ∈ os → optionScope o c args = false)
    (hI : I.Within t) : I.Within (t.refAt os) :=
  ⟨fun f v => (hI.1 f v).imp_right (CallExtra.refAt_of (h _ _ fun _ => Ctor.noConfusion)),
    fun f v w => (hI.2 f v w).imp_right (CallExtra.refAt_of (h _ _ fun _ => Ctor.noConfusion))⟩

omit [Boxes.Ambient] in
/-- No function's group lists a sort option. -/
theorem Functions.sortOptions_rows : (Functions.all ++ Functions.casts).all (fun row =>
    !(((groups.lookup row.group).getD []).any (· ∈ sortOptions))) = true := by
  decide +kernel

omit [Boxes.Ambient] in
theorem Functions.not_sortOption_of_rowOf {c : Ctor} {r : FnRow} (hr : rowOf c = some r)
    {gos : List String} (hg : groups.lookup r.group = some gos) {o : String} (ho : o ∈ gos) :
    o ∉ sortOptions := by
  have hm := List.mem_of_find?_eq_some hr
  have h := List.all_eq_true.mp Functions.sortOptions_rows r hm
  simp only [hg, Option.getD_some, Bool.not_eq_true', List.any_eq_false] at h
  simpa using h o ho

/-- **Functions within `t` are within `t.refSorts`**: no function's group
lists a sort option. -/
theorem Impl.Within.refSorts {t : ProfileTable} {I : Impl} (hI : I.Within t) :
    I.Within t.refSorts :=
  Impl.Within.refAt_of (fun _ _ _ _ hr _ hg _ ho hs =>
    absurd hs (Functions.not_sortOption_of_rowOf hr hg ho)) hI

/-! ## The shims written for a table that agrees on the kinds' options -/

/-- The shims of `ks` depend on the table only through which kinds apply. -/
theorem Rel.aggShimsWith_congr {ks : List AggShimKind} {t t' : ProfileTable} (cat : Catalog)
    (h : ∀ k ∈ ks, ∀ f, k.applies t f = k.applies t' f) :
    ∀ r : Rel, r.aggShimsWith ks t cat = r.aggShimsWith ks t' cat := by
  have hk : AggShimKind.kindOf ks t = AggShimKind.kindOf ks t' := by
    funext f
    simp only [AggShimKind.kindOf]
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.find?_cons, h k List.mem_cons_self f,
        ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')]
  have hm : Measure.shimWith ks t = Measure.shimWith ks t' := by
    funext m; simp [Measure.shimWith, hk]
  have hw : WinFn.shimWith ks t = WinFn.shimWith ks t' := by
    funext f; cases f <;> simp [WinFn.shimWith, hk]
  intro r
  induction r <;> simp_all [Rel.aggShimsWith, shimAggregate, shimWindow]

omit [Boxes.Ambient] in
/-- `t.refSorts` opens what `t` opens at every read off the sort options. -/
theorem ProfileTable.opensAt_refSorts {t : ProfileTable} {p : Read} (hp : p.2.1 ∉ sortOptions) :
    t.refSorts.opensAt p = t.opensAt p := by
  simp [ProfileTable.opensAt, ProfileTable.opens, ProfileTable.refSorts,
    ProfileTable.refAt_allows_of_not_mem hp]

/-- **The shims written for `t.refSorts` are those written for `t`**:
`empty_group_aggregates` is no sort option. -/
theorem Rel.aggShims_refSorts (t : ProfileTable) (cat : Catalog) (r : Rel) :
    r.aggShims t.refSorts cat = r.aggShims t cat := by
  refine Rel.aggShimsWith_congr cat (fun k hk f => ?_) r
  simp only [aggShimKinds, List.mem_singleton] at hk
  subst hk
  simp only [AggShimKind.empty, AggFn.emptyOpen]
  congr 1
  funext p
  cases hb : p.2.1 == "empty_group_aggregates"
  · rfl
  · rw [ProfileTable.opensAt_refSorts (by simp [beq_iff_eq.mp hb, sortOptions])]

/-! ## The written plan -/

/-- **The written plan, peeled** (#2539 C2b): a result `t` allows for
`(r.aggShims t cat).writeSorts`, with functions within `t`, is one
`(t.refSorts).refAt aggShimOptions` allows for `r`, on an engine that keeps a
key's stated placement, for a well-formed plan on a well-formed catalog. -/
theorem Rel.AllowedI.written {t : ProfileTable} (ht : t.HonoursNulls) {I : Impl}
    (hI : I.Within t) {cat : Catalog} (hcat : cat.WF) {r : Rel} (hwf : r.WF cat)
    {out : Relation} (h : ((r.aggShims t cat).writeSorts).AllowedI t I cat out) :
    r.AllowedI (t.refSorts.refAt aggShimOptions) I cat out := by
  have h := Rel.AllowedI.writeSorts ht h
  rw [← Rel.aggShims_refSorts] at h
  exact Rel.AllowedI.aggShims hI.refSorts hcat hwf h

/-! ## The plan the engine runs, lowered -/

/-- **The plan the checker writes for an engine** (`--write-engine`, Python's
`engine_plan`): `r` with the aggregate shims of the engine's table `t`, then every
sort key's NULL placement stated. -/
def Rel.enginePlan (t : ProfileTable) (cat : Catalog) (r : Rel) : Rel :=
  (r.aggShims t cat).writeSorts

/-- `approx u` is the reference's at the options the written plan states: the sort
options and the shims' options. -/
theorem ProfileTable.approx_allows_written {u : ProfileTable} {o : String}
    (ho : o ∈ sortOptions ++ aggShimOptions) (g : String) (ps : List Behaviour) :
    u.approx.allows g o ps = Profile.reference.table.allows g o ps := by
  refine ProfileTable.approx_allows_of_not_mem ?_ g ps
  simp only [sortOptions, aggShimOptions, AggShimKind.options, aggShimKinds, AggShimKind.empty,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp [approxOptions, aggInterpreted]

/-- `approx u` keeps a key's stated placement, as the reference does. -/
theorem ProfileTable.approx_honoursNulls (u : ProfileTable) : u.approx.HonoursNulls := by
  have hn : ∀ g ps, u.approx.allows g "null_order" ps = Profile.reference.table.allows g "null_order" ps :=
    ProfileTable.approx_allows_written (by simp [sortOptions])
  have hc : ∀ g ps, u.approx.allows g "clustered" ps = Profile.reference.table.allows g "clustered" ps :=
    ProfileTable.approx_allows_written (by simp [sortOptions])
  refine ⟨fun b hb c hc' => ?_, fun c hc' => by rwa [hc] at hc'⟩
  rw [hn, reference_allows_stated b hb] at hc'
  simpa using hc'

/-- Peeled back to the plan, the written plan's table is `approx u` at every read. -/
theorem ProfileTable.approx_written_leAt (u : ProfileTable) (p : Read) :
    (u.approx.refSorts.refAt aggShimOptions).LeAt u.approx p := by
  have he : (u.approx.refSorts.refAt aggShimOptions).allows p.1 p.2.1 p.2.2 =
      u.approx.allows p.1 p.2.1 p.2.2 := by
    by_cases hs : p.2.1 ∈ aggShimOptions
    · rw [ProfileTable.refAt_allows_of_mem hs,
        ProfileTable.approx_allows_written (List.mem_append_right _ hs)]
    · rw [ProfileTable.refAt_allows_of_not_mem hs, ProfileTable.refSorts]
      by_cases ht : p.2.1 ∈ sortOptions
      · rw [ProfileTable.refAt_allows_of_mem ht,
          ProfileTable.approx_allows_written (List.mem_append_left _ ht)]
      · rw [ProfileTable.refAt_allows_of_not_mem ht]
  intro b hb
  exact ⟨b, he ▸ hb, by simp [behaviourLe]⟩

omit [Boxes.Ambient] in
/-- A table with the reference's behaviours at a read opens nothing there. -/
theorem ProfileTable.opensAt_of_ref {t : ProfileTable} {p : Read}
    (h : t.allows p.1 p.2.1 p.2.2 = Profile.reference.table.allows p.1 p.2.1 p.2.2) :
    t.opensAt p = false := by
  simp only [ProfileTable.opensAt, ProfileTable.opens, h, List.any_eq_false, Bool.not_eq_true']
  exact fun b hb => by simpa using hb

/-- A table that opens none of the kinds' options covers every plan, whatever table
the shims were written for. -/
theorem Rel.coveredBy_of_closed {ks : List AggShimKind} {w t : ProfileTable}
    (ht : ∀ p : Read, p.2.1 ∈ AggShimKind.options ks → t.opensAt p = false) :
    ∀ r : Rel, r.CoveredBy ks w t
  | .read _ | .values _ _ => trivial
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .orderBy r _ | .distinct r
  | .unnest r _ => Rel.coveredBy_of_closed ht r
  | .cross a b | .join a b _ _ | .unionAll a b | .semi a b _ _ =>
    ⟨Rel.coveredBy_of_closed ht a, Rel.coveredBy_of_closed ht b⟩
  | .window r _ _ _ =>
    ⟨Rel.coveredBy_of_closed ht r, fun _ _ p _ ho hop => absurd hop (by simp [ht p ho])⟩
  | .aggregate r _ _ =>
    ⟨Rel.coveredBy_of_closed ht r, fun _ _ p _ ho hop => absurd hop (by simp [ht p ho])⟩

/-- `approx u`, with the reference's sorts, opens none of the shims' options. -/
theorem ProfileTable.approx_refSorts_closed (u : ProfileTable) (p : Read)
    (hp : p.2.1 ∈ aggShimOptions) : u.approx.refSorts.opensAt p = false := by
  refine ProfileTable.opensAt_of_ref ?_
  have hs : p.2.1 ∉ sortOptions := fun hs => by
    simp only [sortOptions, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h
    · exact aggShimKinds_sortFree.1 (h ▸ hp)
    · exact aggShimKinds_sortFree.2 (h ▸ hp)
  rw [ProfileTable.refSorts, ProfileTable.refAt_allows_of_not_mem hs,
    ProfileTable.approx_allows_written (List.mem_append_right _ hp)]

/-- **The plan an engine runs, back to the plan** (#2539 C2b, ruling 334). The engine
runs `r'`, the plan the checker writes for its table `u` (`Rel.enginePlan`) lowered by
`f`. A result `u` allows for `r'`, with functions `u` allows, is one the approximate
table `approx u` allows for `r` with Lean's functions, where
* every option `r'` reads at which `u` moves off `approx u` has a basis on `approx u`'s
  results (`Rel.allowedI_approx_of_basis`): the bases are decided on the plan the engine
  runs;
* the issue analysis of the written plan over `approx u`'s results reports only assumed
  issues;
* `f` is exact with Lean's functions on the written plan's expressions
  (`Expr.MapExact`): each engine's lowering states it (C3). -/
theorem Rel.AllowedP.lowered {u : ProfileTable}
    (hq : ∀ b ∈ u.allows "agg.quant" "quantile_interp" [],
      b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF")
    {cat : Catalog} (hcat : cat.WF) {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI u.approx cat) {tk : String → List Kind} (hk : cat.HasKinds tk)
    {f : Expr → Expr} {r : Rel} (hwf : r.WF cat)
    (hww : (r.enginePlan u cat).WF cat) (hsw : (r.enginePlan u cat).SmallAllI u.approx cat)
    (hs : (r.enginePlan u cat).looseSubI = true)
    (hm : ((r.enginePlan u cat).mayIssuesA cat A F T true false).all (·.1.assumed) = true)
    (hx : Expr.MapExact f Impl.lean (r.enginePlan u cat).mappedExprs)
    (hwl : ((r.enginePlan u cat).mapExprs f).WF cat)
    (hsl : ((r.enginePlan u cat).mapExprs f).SmallAllI u.approx cat)
    (hb : (((r.enginePlan u cat).mapExprs f).untransferredA u).all (fun o =>
      ((((r.enginePlan u cat).mapExprs f).absorbersA cat A F T tk
        (((r.enginePlan u cat).mapExprs f).untransferredA u)).basis o).isSome) = true)
    {out : Relation} (h : ((r.enginePlan u cat).mapExprs f).AllowedP u cat out) :
    r.AllowedI u.approx Impl.lean cat out := by
  have hap := ProfileTable.approx_approx hq
  have h1 := Rel.allowedI_approx_of_basis hq hcat hA hF hT hk hwl hsl hb h
  have h2 := Rel.AllowedI.mapExprs (.inr hap.noAggExtra) (u := false) hs (fun p hp => by
      simpa using List.all_eq_true.mp hm p (Rel.mayIssuesA_sound hap hcat hA hF hT hww hsw p hp))
    hx h1
  have h3 := Rel.AllowedI.writeSorts (ProfileTable.approx_honoursNulls u) h2
  have h4 := Rel.AllowedI.aggShimsWithBy aggShimKinds_sortFree ⟨fun _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩ hcat hwf
    (Rel.coveredBy_of_closed (ProfileTable.approx_refSorts_closed u) r) h3
  exact Rel.AllowedI.monoOn (fun p _ => ProfileTable.approx_written_leAt u p) h4

end Substrait
