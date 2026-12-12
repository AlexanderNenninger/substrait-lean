import Lean
import Sverify.DuckDB.SQL
import Sverify.Engines.SumGuard
import Sverify.DuckDB.Boxes
import Sverify.Engines.LiftProof

/-!
# DuckDB's lift entries and their proofs (#268)

DuckDB's SQL functions as a `LiftSurface` (`duckSurface`), the types its
generated lift is stated with (`LiftEntry`, `AggEntry`, `Lift`), and the
tactics its entries are proved by (`lift_template`, `lift_agg`,
`lift_noNan`) with their simp sets. The generated entries
(`engines/duckdb/Sverify/DuckDB/Lift/`) import this module. The search for a
template, which reads candidates with the parser, is
`engines/duckdb/Sverify/DuckDB/LiftSearch.lean`: nothing here imports the parser,
so an edit to it checks no entry again (#3392).
-/

namespace Substrait

-- The generator searches DuckDB's lift: DuckDB's black boxes (#1189).
open scoped Substrait.DuckDB

namespace LiftSearch

/-! ## Samples -/

def sampleValues : DuckType → List Value
  | .bigint => [.null, .int 0, .int 1, .int (-1), .int 7, .int (-7), .int (2 ^ 63 - 1), .int (-(2 ^ 63))]
  | .tinyint => [.null, .int 0, .int 1, .int (-1), .int 127, .int (-128)]
  | .double => [.null, .float 0, .float (FloatCode.ofFloat 1.5), .float (FloatCode.ofFloat (-2.5)),
      .float (FloatCode.ofFloat 100), .float (FloatCode.ofFloat 0.5), .float (FloatCode.ofFloat (-2)),
      .float (FloatCode.ofFloat 2), .float (FloatCode.ofFloat (-0.5)), .float (FloatCode.ofFloat 1),
      .float (FloatCode.ofFloat (-1)), .float (FloatCode.ofFloat (-1.5)), .float (FloatCode.ofFloat 3.5),
      .float FloatCode.nan,
      .float FloatCode.posInf, .float FloatCode.negInf, .float FloatCode.negZero, .float FloatCode.negNan]

end LiftSearch

/-- DuckDB's SQL functions as the lift sees them (`DuckDB/SQL.lean`). -/
abbrev duckSurface : LiftSurface DuckFn DuckType DuckAgg Semantics where
  args := DuckFn.args
  result := DuckFn.result
  eval := DuckFn.eval
  Has := DuckType.Has
  HaveAll := DuckType.HaveAll
  aggArg := DuckAgg.arg
  aggResult := DuckAgg.result
  aggEval := DuckAgg.eval
  Native s := s = .duckdb
  substrait := DuckType.substrait
  isDouble t := t == .double
  samples := LiftSearch.sampleValues

/-- A lift entry: the Substrait expression, as JSON over the arguments (field
references `0`, `1`, …), what the parser reads it as, and the proof that this
means what DuckDB's function means (`LiftSurface.Entry`). -/
abbrev LiftEntry (s : Semantics) (f : DuckFn) := duckSurface.Entry (boxes := inferInstance) s f

theorem LiftEntry.of₁ {s : Semantics} {f : DuckFn} {t : DuckType} {tmpl : Expr}
    (hf : f.args = [t])
    (h : ∀ x, t.Has x → (tmpl.evalP Profile.reference [x]).Agree (DuckFn.eval s f [x])) :
    ∀ xs : List Value, DuckType.HaveAll f.args xs →
      (tmpl.evalP Profile.reference xs).Agree (DuckFn.eval s f xs) := by
  intro xs hx; rw [hf] at hx
  match xs, hx with
  | [x], hx => exact h x hx.1

theorem LiftEntry.of₂ {s : Semantics} {f : DuckFn} {t u : DuckType} {tmpl : Expr}
    (hf : f.args = [t, u])
    (h : ∀ x y, t.Has x → u.Has y →
      (tmpl.evalP Profile.reference [x, y]).Agree (DuckFn.eval s f [x, y])) :
    ∀ xs : List Value, DuckType.HaveAll f.args xs →
      (tmpl.evalP Profile.reference xs).Agree (DuckFn.eval s f xs) := by
  intro xs hx; rw [hf] at hx
  match xs, hx with
  | [x, y], hx => exact h x y hx.1 hx.2.1

/-- A lifted aggregate: measures over its argument (field `0`), and an
expression over their results (fields `0`, `1`, …) that finishes it, with the
proof that, on every group, this is what DuckDB's aggregate gives
(`LiftSurface.AggEntry`). -/
abbrev AggEntry (s : Semantics) (g : DuckAgg) := duckSurface.AggEntry (boxes := inferInstance) s g

/-- A value of DuckDB's `DOUBLE` is one `SumGuard` sums (`SumGuard.Has`). -/
theorem DuckType.has_double (v : Value) (h : DuckType.double.Has v) : SumGuard.Has v := by
  cases v <;> simp_all [DuckType.Has, SumGuard.Has, SumGuard.Valid]

/-- A lift table: an entry for each function and aggregate under the
semantics, or none. -/
abbrev Lift (s : Semantics) := duckSurface.Table (boxes := inferInstance) s

namespace LiftSearch

open Lean Meta Elab Command Term
open LoweringSearch (simpArgs)

/-! ## Proving -/

/-- What the proofs evaluate both sides with (`LiftGen.liftTac`): DuckDB's meaning
and the reference's, and the double codes' cases. -/
def evLemmas : Array Name := #[``Substrait.Expr.evalP, ``List.getD_cons_zero, ``List.getD_cons_succ,
    ``Outcome.ok_bind, ``DuckFn.eval, ``DuckFn.excepted, ``DuckFn.meaning, ``DuckFn.evalOwn, ``Semantics.profile,
    ``DuckDBSQL.duck_fdiv_float, ``DuckDBSQL.duck_fmod_float, ``DuckDBSQL.duck_fadd_float,
    ``DuckDBSQL.duck_fsub_float, ``DuckDBSQL.duck_fmul_float, ``DuckDBSQL.duck_fpow_float,
    ``DuckDBSQL.duck_fmath_float, ``DuckDBSQL.duck_bin_null_l, ``DuckDBSQL.duck_bin_null_r,
    ``DuckDBSQL.duck_un_null, ``DuckDBSQL.duck_itof, ``duckElementary, ``FMath.isLog, ``duckSign,
    ``nanCase, ``negInfPow, ``duckNegInfPow, ``isInfCode, ``LiftLemmas.ref_itof_null, ``LiftLemmas.ref_fdiv_float,
    ``LiftLemmas.ref_fdivIeee_float, ``LiftLemmas.ref_fdivIeee_null_l, ``LiftLemmas.ref_fdivIeee_null_r,
    ``DuckDBSQL.fdiv_of_canon_zero, ``ieeeDivZero, ``LiftLemmas.ofInt_zero, ``LiftLemmas.ofInt_pos, ``LiftLemmas.ofInt_eq_zero, ``LiftLemmas.fdiv_nan_r, ``LiftLemmas.fdiv_negNan_r,
    ``LiftLemmas.fdiv_nan_l, ``LiftLemmas.fdiv_negNan_l, ``LiftLemmas.ref_fmod_float, ``LiftLemmas.ref_fdiv_null_l, ``LiftLemmas.ref_fdiv_null_r,
    ``LiftLemmas.ref_fmod_null_l, ``LiftLemmas.ref_fmod_null_r, ``LiftLemmas.apply_eq_int,
    ``LiftLemmas.apply_lt_int, ``LiftLemmas.apply_eq_float, ``LiftLemmas.apply_lt_float, ``LiftLemmas.apply_eq_null_l, ``LiftLemmas.apply_eq_null_r,
    ``LiftLemmas.apply_lt_null_l, ``LiftLemmas.apply_lt_null_r, ``Lowering.ref_eq, ``Lowering.ref_lt, ``Lowering.ref_greatest, ``Lowering.ref_least,
    ``BinFn.apply, ``Value.numPair, ``Value.pick, ``Value.ltB,
    ``Lowering.ref_and, ``Lowering.ref_or, ``FloatCode.ofInt_ne_nan, ``LiftLemmas.ref_fpow_float,
    ``LiftLemmas.ref_fpow_null_l, ``LiftLemmas.ref_fpow_null_r, ``LiftLemmas.ref_ffloor_float,
    ``LiftLemmas.ref_ffloor_null, ``LiftLemmas.ref_fadd_float, ``LiftLemmas.ref_fsub_float,
    ``LiftLemmas.ref_fmul_float, ``LiftLemmas.ref_fadd_null_l, ``LiftLemmas.ref_fadd_null_r,
    ``LiftLemmas.ref_fsub_null_l, ``LiftLemmas.ref_fsub_null_r, ``LiftLemmas.ref_fmul_null_l,
    ``LiftLemmas.ref_fmul_null_r,
    ``LiftLemmas.ite_or, ``FloatCode.canon_zero, ``FloatCode.canon_posInf, ``FloatCode.canon_negInf,
    ``LiftLemmas.canon_of_has, ``LiftLemmas.canon_floor_of_has, ``FloatCode.floor_negZero, ``FloatCode.floor_negNan, ``LiftLemmas.canon_negZero, ``LiftLemmas.canon_negNan, ``LiftLemmas.canon_nan, ``LiftLemmas.canon_one, ``LiftLemmas.canon_negOne,
    ``LiftLemmas.zero_ne_negZero, ``LiftLemmas.negZero_ne_zero, ``LiftLemmas.zero_ne_negNan, ``LiftLemmas.negNan_ne_zero, ``LiftLemmas.posInf_ne_negZero, ``LiftLemmas.negZero_ne_posInf, ``LiftLemmas.posInf_ne_negNan, ``LiftLemmas.negNan_ne_posInf, ``LiftLemmas.negInf_ne_negZero, ``LiftLemmas.negZero_ne_negInf, ``LiftLemmas.negInf_ne_negNan, ``LiftLemmas.negNan_ne_negInf, ``LiftLemmas.nan_ne_negZero, ``LiftLemmas.negZero_ne_nan, ``LiftLemmas.nan_ne_negNan, ``LiftLemmas.negNan_ne_nan, ``LiftLemmas.one_ne_negZero, ``LiftLemmas.negZero_ne_one, ``LiftLemmas.one_ne_negNan, ``LiftLemmas.negNan_ne_one, ``LiftLemmas.negOne_ne_negZero, ``LiftLemmas.negZero_ne_negOne, ``LiftLemmas.negOne_ne_negNan, ``LiftLemmas.negNan_ne_negOne, ``FloatCode.canon_ofInt, ``FloatCode.canon_idem,
    ``Value.isTrue, ``and3, ``or3, ``Lowering.beq_int, ``Lowering.ref_isNull,
    ``Lowering.ref_not, ``Issue.isError, ``LiftLemmas.ref_itof, ``LiftLemmas.ref_fmath_float,
    ``LiftLemmas.ref_fmath_null, ``FloatCode.ofInt_ne_posInf, ``FloatCode.ofInt_ne_negInf,
    ``Bool.false_eq_true, ``ite_false, ``ite_true, ``Bool.or_false, ``Bool.false_or,
    ``Bool.and_false, ``Bool.false_and, ``Bool.or_true, ``Bool.true_and,
    -- The cast of a rounded double (#1655): both sides come to `castOut`.
    ``DuckDBSQL.ref_ftoi_float, ``DuckDBSQL.castOut_ieeeZero, ``LiftLemmas.ref_ftoi_null, ``LiftLemmas.ref_fround_float,
    ``LiftLemmas.ref_fround_null, ``LiftLemmas.ref_fceil_float, ``LiftLemmas.ref_fceil_null,
    ``DuckDBSQL.ref_rounded_float, ``DuckDBSQL.ref_rounded_null, ``DuckDBSQL.duck_rounded_float,
    ``DuckDBSQL.duck_rounded_null, ``DuckDBSQL.ref_rounded_null_duckCast, ``IntRound.code,
    ``LiftLemmas.ref_froundEven_float, ``LiftLemmas.ref_froundEven_null,
    ``DuckDBSQL.duckCast_eq_castOut_roundEven, ``DuckDBSQL.duckCast_null,
    ``Outcome.agree_refl]

/-- What closes an entry whose two sides compute alike. -/
def cheapLemmas : Array Name := #[``Substrait.Expr.evalP, ``List.getD_cons_zero, ``List.getD_cons_succ,
    ``Outcome.ok_bind, ``DuckFn.eval, ``DuckFn.excepted, ``DuckFn.meaning, ``DuckFn.evalOwn, ``Semantics.profile,
    ``LiftLemmas.ref_itof]

/-- DuckDB's lemmas for `LiftGen.liftTac`. -/
def lemmas : LiftGen.Lemmas where
  ev := evLemmas
  cheap := cheapLemmas
  fin := #[``Outcome.Agree, ``Issue.isError, ``DuckDBSQL.fdiv_of_canon_zero, ``ieeeDivZero]
  codes := #[``FloatCode.negZero_eq', ``FloatCode.negNan_eq', ``FloatCode.negInf_eq,
    ``FloatCode.posInf_eq, ``LiftLemmas.nan_eq, ``LiftLemmas.negOne_eq]
  has := ``DuckType.Has

syntax (name := liftTemplateTac) "lift_template " num " [" ident,* "]" : tactic
syntax (name := liftAggTac) "lift_agg" : tactic
syntax (name := liftNoNanTac) "lift_noNan" : tactic

open Tactic in
@[tactic liftTemplateTac] def evalLiftTemplate : Tactic := fun stx => do
  Generated.proveOrAdmit do
    let extra ← stx[3].getSepArgs.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    evalTactic (← LiftGen.liftTac lemmas stx[1].isNatLit?.get! extra)

/-- The proof tactic for an aggregate: compute the measures on the group's
rows, then split on whether any value is not `NULL`. -/
def aggTac (_defs : Array Name) : TermElabM Syntax := do
  let ev ← simpArgs #[``Substrait.Expr.evalP, ``List.getD_cons_zero, ``List.getD_cons_succ,
    ``Outcome.ok_bind, ``LiftLemmas.ref_itof, ``LiftLemmas.ref_itof_null, ``LiftLemmas.ref_approx,
    ``LiftLemmas.ref_fdiv_float,
    ``LiftLemmas.ref_fdiv_null_l, ``LiftLemmas.ref_fdiv_null_r, ``AggFn.apply, ``nanCase, ``isInfCode,
    ``Substrait.Expr.evalP, ``FloatCode.canon_ofInt,
    ``Lowering.beq_int, ``FloatCode.ofInt_ne_posInf, ``FloatCode.ofInt_ne_negInf,
    ``Bool.false_eq_true, ``ite_false, ``ite_true, ``Bool.or_false, ``Bool.false_or,
    ``Bool.and_false, ``Bool.false_and, ``Outcome.Agree, ``List.length_cons, ``Lowering.ref_eq,
    ``Lowering.ref_lt, ``Lowering.ref_not, ``Lowering.ref_isNull, ``LiftLemmas.apply_eq_int,
    ``LiftLemmas.apply_lt_int, ``LiftLemmas.apply_eq_float, ``LiftLemmas.apply_lt_float, ``Value.isTrue, ``decide_false, ``Bool.not_false]
  `(tactic| first
    -- `SUM` and `AVG` of doubles from the guarded measure and the extremes (`SumGuard`).
    | (intro vs hvs
       first
       | exact SumGuard.agree .fsum (Or.inl rfl) vs fun v h => DuckType.has_double v (hvs v h)
       | exact SumGuard.agree .avg (Or.inr rfl) vs fun v h => DuckType.has_double v (hvs v h)
       -- The reference's entry: the plain `SUM` or `AVG`.
       | exact SumGuard.agree_plain .fsum (Or.inl rfl) vs
       | exact SumGuard.agree_plain .avg (Or.inr rfl) vs)
    | (
    intro vs hvs
    simp only [List.map_cons, List.map_nil, Measure.eval, Measure.inputs, Measure.kept,
      List.map_map, Function.comp_def, Substrait.Expr.eval, List.getD_cons_zero, List.map_id',
      DuckAgg.eval, Bool.false_eq_true, ite_false]
    -- The values of a `BIGINT` column are integers (or NULL, left out).
    have hint : ∀ v ∈ List.filter (fun x => x != Value.null) vs, ∃ i, v = .int i := fun v hv => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hv
      have := hvs v h1
      cases v <;> simp_all [DuckType.Has, DuckAgg.arg]
    first
      | (simp only [Substrait.Expr.evalP, List.getD_cons_zero, List.getD_cons_succ, Outcome.ok_bind]
         exact Outcome.agree_refl _)
      | (generalize List.filter (fun x => x != Value.null) vs = xs at hint
         cases xs with
         | nil => simp [$ev,*]
         | cons x xs =>
           have hne := FloatCode.ofInt_ne_zero (i := ((xs.length + 1 : Nat) : Int)) (by omega)
           have hsum := DuckDBSQL.sumOf_int_vals hint
           simp only [$ev,*, hne, hsum, decide_false])))

open Tactic in
@[tactic liftAggTac] def evalLiftAgg : Tactic := fun _ => do
  Generated.proveOrAdmit do evalTactic (← aggTac #[])

/-- The proof that no measure of an entry has a domain error under DuckDB's semantics: none under the
reference's (no claim); the guarded sum and the extremes by `SumGuard.noNan`; any other aggregate's
measures are not sums of doubles. -/
def noNanTac : TermElabM Syntax :=
  `(tactic| (
    intro hs vs hvs
    first
    | exact absurd hs (by decide)
    | exact SumGuard.noNan_all .fsum (Or.inl rfl) vs fun v h => DuckType.has_double v (hvs v h)
    | exact SumGuard.noNan_all .avg (Or.inr rfl) vs fun v h => DuckType.has_double v (hvs v h)
    | simp [List.all, AggFn.makesNan, AggFn.nanCase]))

open Tactic in
@[tactic liftNoNanTac] def evalLiftNoNan : Tactic := fun _ => do
  Generated.proveOrAdmit do evalTactic (← noNanTac)

end LiftSearch
end Substrait
