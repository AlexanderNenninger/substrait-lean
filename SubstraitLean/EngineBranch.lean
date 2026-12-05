import SubstraitLean.ContractCheck
import Sverify.Polars.Runs
import Sverify.DuckDB.Runs

/-!
# Each plan's branch of D77 (#2987, rulings 342 B3/B4 and 349 D3)

An engine's soundness has two branches (D77, `Engine.sound_join`). The checker decides a
plan's per engine: branch (i), the run over the approximate table
(`Engine.SoundRuns`), exactly where `Engine.branchB` holds, the plan clause
`Engine.loweredPlanB` and `Rel.leanB` (ruling 349 D3); branch (ii), the earlier statement,
everywhere else. The report's `d77_branch` names it per engine, with the reasons a plan
stays on branch (ii) (ruling 342 B3).

Spark's branch (i) waits on #2824's S6 (ruling 312): the report names branch (ii) for it.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- **The checker's decision of branch (i)** (ruling 349 D3): only Lean-exact entries
reached, and the plan clause. The cheap syntactic test goes first. -/
def Engine.branchB (E : Engine) {p : Profile} (L : Lowering p) (Fl : L.LeanFlags)
    (cat : Catalog) (A : String → List AVal) (F : String → List Fact) (T : WindowKeys)
    (tk : String → List Kind) (r : Rel) : Bool :=
  r.leanB Fl && Engine.loweredPlanB E.table cat A F T tk L.lowerE r

/-- `Engine.branchB` is branch (i)'s decided plan part. -/
theorem Engine.branchB_iff {E : Engine} {p : Profile} {L : Lowering p} {Fl : L.LeanFlags}
    {cat : Catalog} {A : String → List AVal} {F : String → List Fact} {T : WindowKeys}
    {tk : String → List Kind} {r : Rel} :
    E.branchB L Fl cat A F T tk r = true ↔
      Engine.LoweredPlan E.table cat A F T tk L.lowerE r ∧ r.leanB Fl = true := by
  rw [Engine.branchB, Bool.and_eq_true, Engine.loweredPlanB_iff]
  exact and_comm

/-- **The decided Bool gives branch (i)'s side** (ruling 349 D1, D3): where the checker
decides branch (i) and the data meets the data part, `Engine.LoweredSide` holds, which
`Engine.sound_join` reads at `d = true`. -/
theorem Engine.loweredSide_of_branchB {E : Engine} {p : Profile} {L : Lowering p}
    {Fl : L.LeanFlags} {cat : Catalog} {A : String → List AVal} {F : String → List Fact}
    {T : WindowKeys} {tk : String → List Kind} {r : Rel} (hcat : cat.WF)
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) (hT : T.SoundAllI E.table.approx cat)
    (hk : cat.HasKinds tk) (hsm : r.SmallAllI E.table.approx cat)
    (hb : E.branchB L Fl cat A F T tk r = true) : Engine.LoweredSide E L Fl cat r := by
  simp only [Engine.branchB, Bool.and_eq_true] at hb
  exact ⟨A, F, T, tk, hcat, hA, hF, hT, hk, hsm, hb.2, hb.1⟩

/-- The name of a function, for the report. -/
def ctorName (c : Functions.Ctor) : String := ((Functions.rowOf c).map (·.name)).getD "?"

/-- The functions an expression calls whose entries are not flagged Lean-exact. -/
def Expr.unflagged {p : Profile} {L : Lowering p} (Fl : L.LeanFlags) : Expr → List String
  | .lit _ | .field _ => []
  | .un f a => (if Fl.un f then [] else [ctorName (.un f)]) ++ a.unflagged Fl
  | .bin f a b => (if Fl.bin f then [] else [ctorName (.bin f)]) ++ a.unflagged Fl ++
    b.unflagged Fl
  | .ifThen c t e => c.unflagged Fl ++ t.unflagged Fl ++ e.unflagged Fl
  | .hof _ l b => l.unflagged Fl ++ b.unflagged Fl

/-- Why a plan stays on branch (ii): the parts of `Engine.branchB` that fail, in the
report's words. -/
def Engine.branchReasons (E : Engine) {p : Profile} (L : Lowering p) (Fl : L.LeanFlags)
    (cat : Catalog) (A : String → List AVal) (F : String → List Fact) (T : WindowKeys)
    (tk : String → List Kind) (r : Rel) : List String :=
  let lowered := r.mapExprs L.lowerE
  let os := lowered.untransferredA (E.table.refSorts.refAt aggShimOptions)
  let a := lowered.absorbersA cat A F T tk os
  let unbased := os.filter fun o => (a.basis o).isNone
  let unflagged := (r.mappedExprs.flatMap (Expr.unflagged Fl)).eraseDups
  (if r.mappedExprs.all (fun e => (L.lower e).isSome) then [] else ["not lowered"]) ++
  (if unflagged.isEmpty then [] else [s!"correcting entries: {", ".intercalate unflagged}"]) ++
  (if r.checkWF cat then [] else ["not well-formed"]) ++
  (if r.looseSubI then [] else ["DISTINCT or UNNEST"]) ++
  (if (r.mayIssuesA cat A F T true false).all (·.1.assumed) then []
    else ["an unassumed issue on the approximate results"]) ++
  (if lowered.checkWF cat then [] else ["the lowered plan is not well-formed"]) ++
  (if unbased.isEmpty then [] else [s!"no basis: {", ".intercalate unbased}"])

open Lean (Json toJson) in
/-- The branch an engine takes for the plan, and why it stays on (ii). -/
def Engine.branchJson (E : Engine) {p : Profile} (L : Lowering p) (Fl : L.LeanFlags)
    (cat : Catalog) (A : String → List AVal) (F : String → List Fact) (T : WindowKeys)
    (tk : String → List Kind) (r : Rel) : Json :=
  let i := E.branchB L Fl cat A F T tk r
  Json.mkObj [("branch", toJson (if i then "i" else "ii")),
    ("reasons", toJson (if i then [] else E.branchReasons L Fl cat A F T tk r))]

open Lean (Json toJson) in
/-- **The report's `d77_branch`** (ruling 342 B3): per engine, branch (i) or (ii), and
why a plan stays on (ii). -/
def _root_.Substrait.Rel.d77BranchJson (r : Rel) (cat : Catalog) (A : String → List AVal)
    (F : String → List Fact) (T : WindowKeys) (tk : String → List Kind) : Json :=
  Json.mkObj [
    ("duckdb", (Engine.duckdb {} rfl).branchJson Lowering.duckdb Lowering.duckdbFlags cat A F T tk r),
    ("polars", Engine.polars.branchJson Lowering.polars Lowering.polarsFlags cat A F T tk r),
    -- TODO(#2824 S6): Spark's branch (i), once Spark's ordered pick is resolved in Lean.
    ("spark", Json.mkObj [("branch", toJson "ii"),
      ("reasons", toJson ["Spark's branch (i) waits on #2824's S6"])])]

end Substrait
