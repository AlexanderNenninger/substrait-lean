import Lean
import Sverify.Spark.SQL
import Sverify.Engines.LiftSearch
import Sverify.Engines.SumGuard
import Sverify.Spark.LiftCache

/-!
# The lift generator for Spark SQL (#866 C)

`generate_spark_lift L : s using [lemmas] cache c` builds, at build time, what Spark's
SQL functions (`SparkFn`, `engines/spark/Sverify/Spark/SQL.lean`) lift to:
for each, a Substrait expression over its arguments, proved to agree with
`SparkFn.eval` (Spark's profile, or the reference's) for every argument of the function's types.
The search, the proofs' shape and the writer are the surface's
(`engines/Sverify/Engines/LiftSearch.lean`); this module is Spark's surface
(`sparkSurface`), its proofs' simp sets, and the command. It runs in
`python/scripts/lean/RegenLift.lean` (`poe regen-lift`), which writes the entries to
`engines/spark/Sverify/Spark/Lift` and, under the reference, `Lift/Reference`; a build
checks them.

Spark has no black boxes: the proofs read the reference's evaluator with
`Boxes.Ambient.none`, as Spark's lowering does.
-/

namespace Substrait

attribute [local instance] Boxes.Ambient.none

/-- A value of Spark's `BIGINT` is `NULL` or an integer. -/
theorem SparkType.has_bigint (v : Value) (h : SparkType.bigint.Has v) : v = .null ∨ ∃ i, v = .int i := by
  cases v <;> simp_all [SparkType.Has]

namespace SparkLiftSearch

/-! ## Samples -/

def sampleValues : SparkType → List Value
  | .bigint => [.null, .int 0, .int 1, .int (-1), .int 7, .int (-7), .int (2 ^ 63 - 1), .int (-(2 ^ 63))]
  | .double => [.null, .float 0, .float (FloatCode.ofFloat 1.5), .float (FloatCode.ofFloat (-2.5)),
      .float (FloatCode.ofFloat 100), .float (FloatCode.ofFloat 0.5), .float (FloatCode.ofFloat (-2)),
      .float (FloatCode.ofFloat 2), .float (FloatCode.ofFloat (-0.5)), .float (FloatCode.ofFloat 1),
      .float (FloatCode.ofFloat (-1)), .float (FloatCode.ofFloat (-1.5)), .float (FloatCode.ofFloat 3.5),
      .float FloatCode.nan,
      .float FloatCode.posInf, .float FloatCode.negInf, .float FloatCode.negZero, .float FloatCode.negNan]

end SparkLiftSearch

/-- Spark's SQL functions as the lift sees them (`Spark/SQL.lean`). -/
abbrev sparkSurface : LiftSurface SparkFn SparkType SparkAgg SparkSem where
  args := SparkFn.args
  result := SparkFn.result
  eval := SparkFn.eval
  Has := SparkType.Has
  HaveAll := SparkType.HaveAll
  aggArg := SparkAgg.arg
  aggResult := SparkAgg.result
  aggEval := SparkAgg.eval
  Native s := s = .spark
  substrait := SparkType.substrait
  isDouble t := t == .double
  samples := SparkLiftSearch.sampleValues

/-- A Spark lift entry (`LiftSurface.Entry`). -/
abbrev SparkLiftEntry (s : SparkSem) (f : SparkFn) := sparkSurface.Entry (boxes := inferInstance) s f

theorem SparkLiftEntry.of₁ {s : SparkSem} {f : SparkFn} {t : SparkType} {tmpl : Expr}
    (hf : f.args = [t])
    (h : ∀ x, t.Has x → (tmpl.evalP Profile.reference [x]).Agree (SparkFn.eval s f [x])) :
    ∀ xs : List Value, SparkType.HaveAll f.args xs →
      (tmpl.evalP Profile.reference xs).Agree (SparkFn.eval s f xs) := by
  intro xs hx; rw [hf] at hx
  match xs, hx with
  | [x], hx => exact h x hx.1

theorem SparkLiftEntry.of₂ {s : SparkSem} {f : SparkFn} {t u : SparkType} {tmpl : Expr}
    (hf : f.args = [t, u])
    (h : ∀ x y, t.Has x → u.Has y →
      (tmpl.evalP Profile.reference [x, y]).Agree (SparkFn.eval s f [x, y])) :
    ∀ xs : List Value, SparkType.HaveAll f.args xs →
      (tmpl.evalP Profile.reference xs).Agree (SparkFn.eval s f xs) := by
  intro xs hx; rw [hf] at hx
  match xs, hx with
  | [x, y], hx => exact h x y hx.1 hx.2.1

/-- A lifted Spark aggregate (`LiftSurface.AggEntry`): none yet. -/
abbrev SparkAggEntry (s : SparkSem) (g : SparkAgg) := sparkSurface.AggEntry (boxes := inferInstance) s g

/-- Spark's lift table (`LiftSurface.Table`). -/
abbrev SparkLift (s : SparkSem) := sparkSurface.Table (boxes := inferInstance) s

/-- A value of Spark's `DOUBLE` is one `SumGuard` sums (`SumGuard.Has`). -/
theorem SparkType.has_double (v : Value) (h : SparkType.double.Has v) : SumGuard.Has v := by
  cases v <;> simp_all [SparkType.Has, SumGuard.Has, SumGuard.Valid]

namespace SparkLiftSearch

open Lean Meta Elab Command Term

/-- Read a candidate as the parser does. -/
def parse (f : SparkFn) (j : Json) : Option Substrait.Expr := sparkSurface.parse f j

deriving instance Lean.ToExpr for SparkType
deriving instance Lean.ToExpr for SparkSem

deriving instance Lean.ToExpr for SparkAgg

unsafe def evalSparkSemImpl (e : Lean.Expr) : TermElabM SparkSem :=
  Meta.evalExpr SparkSem (Lean.mkConst ``SparkSem) e
@[implemented_by evalSparkSemImpl] opaque evalSparkSem (e : Lean.Expr) : TermElabM SparkSem

unsafe def evalSparkFnImpl (e : Lean.Expr) : TermElabM SparkFn :=
  Meta.evalExpr SparkFn (Lean.mkConst ``SparkFn) e
@[implemented_by evalSparkFnImpl] opaque evalSparkFn (e : Lean.Expr) : TermElabM SparkFn

unsafe def evalSparkAggImpl (e : Lean.Expr) : TermElabM SparkAgg :=
  Meta.evalExpr SparkAgg (Lean.mkConst ``SparkAgg) e
@[implemented_by evalSparkAggImpl] opaque evalSparkAgg (e : Lean.Expr) : TermElabM SparkAgg

/-! ## Proving -/

/-- What closes an entry whose two sides compute alike. -/
def cheapLemmas : Array Name := #[``Substrait.Expr.evalP, ``List.getD_cons_zero, ``List.getD_cons_succ,
    ``Outcome.ok_bind, ``SparkFn.eval, ``SparkSem.profile, ``SparkFn.meaningIn, ``SparkFn.meaning,
    ``SparkSQL.spark_bin, ``SparkSQL.spark_un,
    ``sparkBin, ``sparkUn, ``Option.getD_none, ``LiftLemmas.ref_itof]

/-- What the proofs evaluate both sides with (`LiftGen.liftTac`): Spark's
profile over the reference, and the reference's functions and the double
codes' cases (`LiftLemmas`). -/
def evLemmas : Array Name := cheapLemmas ++ #[
    ``sparkPow, ``FMath.sparkNull, ``Option.getD_some, ``nanCase, ``negInfPow, ``powOneInf, ``isInfCode,
    ``LiftLemmas.ref_itof_null, ``LiftLemmas.ref_fdiv_float, ``LiftLemmas.ofInt_zero,
    ``LiftLemmas.ofInt_pos, ``LiftLemmas.ofInt_eq_zero, ``LiftLemmas.fdiv_nan_r, ``LiftLemmas.fdiv_negNan_r,
    ``LiftLemmas.fdiv_nan_l, ``LiftLemmas.fdiv_negNan_l, ``LiftLemmas.ref_fmod_float,
    ``LiftLemmas.ref_fdiv_null_l, ``LiftLemmas.ref_fdiv_null_r, ``LiftLemmas.ref_fmod_null_l,
    ``LiftLemmas.ref_fmod_null_r, ``LiftLemmas.apply_eq_int, ``LiftLemmas.apply_lt_int,
    ``LiftLemmas.apply_eq_float, ``LiftLemmas.apply_lt_float, ``LiftLemmas.apply_eq_null_l,
    ``LiftLemmas.apply_eq_null_r, ``LiftLemmas.apply_lt_null_l, ``LiftLemmas.apply_lt_null_r,
    ``Lowering.ref_eq, ``Lowering.ref_lt, ``Lowering.ref_greatest, ``Lowering.ref_least, ``BinFn.apply,
    ``Value.numPair, ``Value.pick, ``Value.ltB, ``Lowering.ref_and, ``Lowering.ref_or,
    ``FloatCode.ofInt_ne_nan, ``LiftLemmas.ref_fpow_float, ``LiftLemmas.ref_fpow_null_l,
    ``LiftLemmas.ref_fpow_null_r, ``LiftLemmas.ref_ffloor_float, ``LiftLemmas.ref_ffloor_null,
    ``LiftLemmas.ref_fadd_float, ``LiftLemmas.ref_fsub_float, ``LiftLemmas.ref_fmul_float,
    ``LiftLemmas.ref_fadd_null_l, ``LiftLemmas.ref_fadd_null_r, ``LiftLemmas.ref_fsub_null_l,
    ``LiftLemmas.ref_fsub_null_r, ``LiftLemmas.ref_fmul_null_l, ``LiftLemmas.ref_fmul_null_r,
    ``LiftLemmas.fmod_of_inf, ``LiftLemmas.ite_or, ``FloatCode.canon_zero, ``FloatCode.canon_posInf,
    ``FloatCode.canon_negInf, ``LiftLemmas.canon_of_has, ``LiftLemmas.canon_floor_of_has,
    ``FloatCode.floor_negZero, ``FloatCode.floor_negNan, ``LiftLemmas.canon_negZero,
    ``LiftLemmas.canon_negNan, ``LiftLemmas.canon_nan, ``LiftLemmas.canon_one, ``LiftLemmas.canon_negOne,
    ``LiftLemmas.zero_ne_negZero, ``LiftLemmas.negZero_ne_zero, ``LiftLemmas.zero_ne_negNan,
    ``LiftLemmas.negNan_ne_zero, ``LiftLemmas.posInf_ne_negZero, ``LiftLemmas.negZero_ne_posInf,
    ``LiftLemmas.posInf_ne_negNan, ``LiftLemmas.negNan_ne_posInf, ``LiftLemmas.negInf_ne_negZero,
    ``LiftLemmas.negZero_ne_negInf, ``LiftLemmas.negInf_ne_negNan, ``LiftLemmas.negNan_ne_negInf,
    ``LiftLemmas.nan_ne_negZero, ``LiftLemmas.negZero_ne_nan, ``LiftLemmas.nan_ne_negNan,
    ``LiftLemmas.negNan_ne_nan, ``LiftLemmas.one_ne_negZero, ``LiftLemmas.negZero_ne_one,
    ``LiftLemmas.one_ne_negNan, ``LiftLemmas.negNan_ne_one, ``LiftLemmas.negOne_ne_negZero,
    ``LiftLemmas.negZero_ne_negOne, ``LiftLemmas.negOne_ne_negNan, ``LiftLemmas.negNan_ne_negOne,
    ``FloatCode.canon_ofInt, ``FloatCode.canon_idem, ``Value.isTrue, ``and3, ``or3, ``Lowering.beq_int,
    ``Lowering.ref_isNull, ``Lowering.ref_not, ``Issue.isError, ``LiftLemmas.ref_fmath_float,
    ``LiftLemmas.ref_fmath_null, ``FloatCode.ofInt_ne_posInf, ``FloatCode.ofInt_ne_negInf,
    ``Bool.false_eq_true, ``ite_false, ``ite_true, ``Bool.or_false, ``Bool.false_or, ``Bool.and_false,
    ``Bool.false_and, ``Bool.or_true, ``Bool.true_and, ``Outcome.agree_refl]

/-- The evaluation of both sides that holds whatever the arguments' doubles
are, run once before the cases of `-0.0` and the negative NaN (`Lemmas.once`).
It takes `=` and `<` only as far as `BinFn.apply` and leaves their comparison
of two values, and `canon`, to the cases: unfolding those here makes `power`'s
proof slower. -/
def onceLemmas : Array Name := cheapLemmas ++ #[``sparkPow, ``Lowering.ref_eq, ``Lowering.ref_lt,
    ``Lowering.ref_and, ``Lowering.ref_or, ``Lowering.ref_not, ``LiftLemmas.ref_ffloor_float,
    ``LiftLemmas.ref_ffloor_null, ``isTrue_and3, ``isTrue_or3]

/-- Spark's lemmas for `LiftGen.liftTac`. -/
def lemmas : LiftGen.Lemmas where
  once := onceLemmas
  ev := evLemmas
  cheap := cheapLemmas
  fin := #[``Outcome.Agree, ``Issue.isError]
  codes := #[``FloatCode.negZero_eq', ``FloatCode.negNan_eq', ``FloatCode.negInf_eq,
    ``FloatCode.posInf_eq, ``LiftLemmas.nan_eq, ``LiftLemmas.negOne_eq]
  has := ``SparkType.Has

/-- The generated module a function's entry goes to: entries of an area
check in parallel, each in a process of its own. -/
def areaOf (c : Name) : String :=
  match c.componentsRev.head!.toString with
  | "elementary" => "Math"
  | "castBigintDouble" | "castDoubleBigint" => "Casts"
  | _ => "Arith"

syntax (name := sparkLiftTemplateTac) "spark_lift_template " num " [" ident,* "]" : tactic
syntax (name := sparkLiftAggTac) "spark_lift_agg" : tactic
syntax (name := sparkLiftNoNanTac) "spark_lift_noNan" : tactic

/-- The proof tactic for an entry: a template that is its meaning, as the reference's
guarded `power` (ruling 389), needs no splits, so unfold the meaning and compare first;
otherwise `LiftGen.liftTac`. -/
def sparkLiftTac (n : Nat) (extra : Array Name) : TermElabM Syntax := do
  let same ← if n == 1 then `(tactic| (intro x _; simp only [SparkFn.eval, SparkSem.profile,
      SparkFn.meaningIn, SparkFn.powOneInfE]; with_reducible exact Outcome.agree_refl _))
    else `(tactic| (intro x y _ _; simp only [SparkFn.eval, SparkSem.profile,
      SparkFn.meaningIn, SparkFn.powOneInfE]; with_reducible exact Outcome.agree_refl _))
  let rest : TSyntax `tactic := ⟨← LiftGen.liftTac lemmas n extra⟩
  `(tactic| first | $same:tactic | $rest:tactic)

open Tactic in
@[tactic sparkLiftTemplateTac] def evalSparkLiftTemplate : Tactic := fun stx => do
  Generated.proveOrAdmit do
    let extra ← stx[3].getSepArgs.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    evalTactic (← sparkLiftTac stx[1].isNatLit?.get! extra)

/-- The proof tactic for an aggregate (DuckDB's `LiftSearch.aggTac` without its exact integer
sum): `SUM` and `AVG` of doubles from the guarded measure and the extremes (`SumGuard`), or the
measures computed on the group's rows. -/
def aggTac : TermElabM Syntax :=
  `(tactic| first
    | (intro vs hvs
       first
       | exact SumGuard.agree .fsum (Or.inl rfl) vs fun v h => SparkType.has_double v (hvs v h)
       | exact SumGuard.agree .avg (Or.inr rfl) vs fun v h => SparkType.has_double v (hvs v h)
       | exact SumGuard.agree_plain .fsum (Or.inl rfl) vs
       | exact SumGuard.agree_plain .avg (Or.inr rfl) vs)
    | (intro vs hvs
       simp only [List.map_cons, List.map_nil, Measure.eval, Measure.inputs, Measure.kept,
         List.map_map, Function.comp_def, Substrait.Expr.eval, List.getD_cons_zero, List.map_id',
         SparkAgg.eval, Bool.false_eq_true, ite_false]
       simp only [Substrait.Expr.evalP, List.getD_cons_zero, List.getD_cons_succ, Outcome.ok_bind]
       exact Outcome.agree_refl _))

open Tactic in
@[tactic sparkLiftAggTac] def evalSparkLiftAgg : Tactic := fun _ => do
  Generated.proveOrAdmit do evalTactic (← aggTac)

/-- No measure of an entry has a domain error under Spark's semantics: the guarded sum and the
extremes by `SumGuard.noNan`; a sum of converted `BIGINT`s by `SumGuard.noNan_itof`; any other
aggregate's measures are not sums of doubles. -/
def noNanTac : TermElabM Syntax :=
  `(tactic| (
    intro _ vs hvs
    first
    | exact SumGuard.noNan_all .fsum (Or.inl rfl) vs fun v h => SparkType.has_double v (hvs v h)
    | exact SumGuard.noNan_all .avg (Or.inr rfl) vs fun v h => SparkType.has_double v (hvs v h)
    | exact SumGuard.noNan_itof .avg (Or.inr rfl) vs fun v h => SparkType.has_bigint v (hvs v h)
    | exact SumGuard.noNan_itof .fsum (Or.inl rfl) vs fun v h => SparkType.has_bigint v (hvs v h)
    | simp [List.all, AggFn.makesNan, AggFn.nanCase]))

open Tactic in
@[tactic sparkLiftNoNanTac] def evalSparkLiftNoNan : Tactic := fun _ => do
  Generated.proveOrAdmit do evalTactic (← noNanTac)

/-- Spark's surface, for the generator. -/
def spec : LiftGen.Spec SparkFn SparkType SparkAgg SparkSem where
  surface := sparkSurface
  surfaceE := Lean.mkConst ``sparkSurface
  fnType := ``SparkFn
  aggType := ``SparkAgg
  semType := ``SparkSem
  argsName := ``SparkFn.args
  evalName := ``SparkFn.eval
  hasName := ``SparkType.Has
  aggArgName := ``SparkAgg.arg
  aggEvalName := ``SparkAgg.eval
  refusedName := ``SparkFn.refused
  nativeName := ``SparkSem.spark
  entryName := ``SparkLiftEntry
  aggEntryName := ``SparkAggEntry
  tableName := ``SparkLift
  of₁ := ``SparkLiftEntry.of₁
  of₂ := ``SparkLiftEntry.of₂
  parseName := ``SparkLiftSearch.parse
  eqns := [``BinFn.apply, ``BinFn.issue, ``UnFn.apply, ``UnFn.issue, ``SparkFn.eval, ``SparkSem.profile,
    ``SparkFn.meaningIn,
    ``sparkBin,
    ``sparkUn, ``nanCase]
  evalFn := evalSparkFn
  evalAgg := evalSparkAgg
  evalSem := evalSparkSem
  tyE := toExpr
  aggE := toExpr
  refused := SparkFn.refused
  mark := SparkAgg.mark
  semName := SparkSem.name
  native := fun s => s == .spark
  fnSql := SparkFn.sql
  aggSql := SparkAgg.sql
  liftTac := sparkLiftTac
  aggTac := aggTac
  noNanTac := noNanTac
  areaOf := areaOf
  generator := "engines/spark/Sverify/Spark/LiftSearch.lean"
  searchModule := "Sverify.Spark.LiftSearch"
  opens := "attribute [local instance] Substrait.Boxes.Ambient.none\n\n"
  templateTac := "spark_lift_template"
  aggTacSrc := "spark_lift_agg"
  noNanTacSrc := "spark_lift_noNan"

syntax (name := generateSparkLift) "generate_spark_lift " ident " : " term " using " "[" ident,* "]"
  " cache " ident (" writing " str)? : command

/-- `generate_spark_lift L : s using [lemmas] cache c (writing dir)?`: Spark's
lift table `L : SparkLift s`, with `L.coverage` and, when every function has
an entry, `L.total` (`LiftGen.generate`). -/
@[command_elab generateSparkLift]
def elabGenerateSparkLift : CommandElab := fun stx => do
  Generated.requireChecked "generate_spark_lift"
  let extra ← (stx[6].getSepArgs).mapM fun i => liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
  let cacheName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[9])
  let writeDir : Option String := if stx[10].isNone then none else stx[10][1].isStrLit?
  let hints ← liftTermElabM (LiftGen.evalHints cacheName)
  LiftGen.generate spec stx[1].getId ⟨stx[3]⟩ extra (LiftGen.hintRows hints) writeDir

end SparkLiftSearch
end Substrait
