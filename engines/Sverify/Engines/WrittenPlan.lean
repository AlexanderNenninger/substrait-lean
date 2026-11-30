import Sverify.Engines.RelShims
import Sverify.Engines.AggShims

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

end Substrait
