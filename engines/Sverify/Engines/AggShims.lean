import Sverify.Engines.AggShims.Kind
import Sverify.Engines.AggShims.Empty

/-!
# Aggregate shims written into the plan (#2539 B2, ruling 289 R3)

`Rel.aggShims t` writes the reference's value into the plan wherever the
engine's table `t` allows an aggregate a behaviour the reference does not, at
an option one of `aggShimKinds` decides. The writers then render the plan as it
is. Each kind is a module of `AggShims/` with one line here; the rewrite and its
proof over any list of kinds are `AggShims/Kind.lean`'s.

* `AggShimKind.empty` (`AggShims/Empty.lean`): `empty_group_aggregates`, a
  `SUM`, `AVG` or `array_agg` of no values, through a `COUNT` beside it.

`Rel.AllowedI.aggShims`: a result `t` allows for the rewritten plan is one
`t.refAt aggShimOptions` allows for the plan, the engine's table with the
reference's behaviour at those options, for a well-formed plan on a
well-formed catalog.
-/

namespace Substrait
variable [Boxes.Ambient]

/-- **The kinds** `Rel.aggShims` writes, one line each. -/
def aggShimKinds : List AggShimKind := [AggShimKind.empty]

/-- The options whose behaviours `Rel.aggShims` writes into the plan. -/
def aggShimOptions : List String := AggShimKind.options aggShimKinds

/-- **The plan with the aggregate shims of `t` written** (ruling 289 R3). The
catalog gives a window's input arity. -/
def Rel.aggShims (t : ProfileTable) (cat : Catalog) (r : Rel) : Rel :=
  r.aggShimsWith aggShimKinds t cat

theorem aggShimKinds_sortFree : AggShimKind.SortFree aggShimKinds := by
  simp [AggShimKind.SortFree, AggShimKind.options, aggShimKinds, AggShimKind.empty]

/-- Every plan is covered: the one kind's option is read only by the functions
it shims. -/
theorem Rel.covered_aggShimKinds (t : ProfileTable) (r : Rel) : r.Covered aggShimKinds t :=
  Rel.covered_of (Measure.covered_empty t) (WinFn.covered_empty t) r

/-- **The aggregate shims are sound** (ruling 289 R3): a result `t` allows for
the rewritten plan, with functions `t` allows, is one `t.refAt aggShimOptions`
allows for the plan, for a well-formed plan on a well-formed catalog. -/
theorem Rel.AllowedI.aggShims {t : ProfileTable} {I : Impl} (hI : I.Within t) {cat : Catalog}
    (hcat : cat.WF) {r : Rel} (hwf : r.WF cat) {out : Relation}
    (h : (r.aggShims t cat).AllowedI t I cat out) : r.AllowedI (t.refAt aggShimOptions) I cat out :=
  Rel.AllowedI.aggShimsWith aggShimKinds_sortFree hI hcat hwf (Rel.covered_aggShimKinds t r) h

/-- **The aggregate shims are sound**, for some functions `t` allows. -/
theorem Rel.AllowedP.aggShims {t : ProfileTable} {cat : Catalog} (hcat : cat.WF) {r : Rel}
    (hw : r.WF cat) {out : Relation} :
    (r.aggShims t cat).AllowedP t cat out → r.AllowedP (t.refAt aggShimOptions) cat out :=
  fun ⟨I, hI, h⟩ => ⟨I, hI.refAt, Rel.AllowedI.aggShims hI hcat hw h⟩

end Substrait
