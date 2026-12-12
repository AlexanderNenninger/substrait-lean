import Lean
import Sverify.Spark.LiftProof
import Sverify.Engines.LiftSearch
import Sverify.Spark.LiftCache

/-!
# The lift generator for Spark SQL (#866 C)

`generate_spark_lift L : s using [lemmas] cache c` builds, at build time, what Spark's
SQL functions (`SparkFn`, `engines/spark/Sverify/Spark/SQL.lean`) lift to:
for each, a Substrait expression over its arguments, proved to agree with
`SparkFn.eval` (Spark's profile, or the reference's) for every argument of the function's types.
The search and the writer are the surface's
(`engines/Sverify/Engines/LiftSearch.lean`); this module is the command. Spark's
surface (`sparkSurface`), the entries' types and the proofs' tactics and simp
sets are in `engines/spark/Sverify/Spark/LiftProof.lean`, which the generated
entries import. The command runs in
`python/scripts/lean/RegenLift.lean` (`poe regen-lift`), which writes the entries to
`engines/spark/Sverify/Spark/Lift` and, under the reference, `Lift/Reference`; a build
checks them.

Spark has no black boxes: the proofs read the reference's evaluator with
`Boxes.Ambient.none`, as Spark's lowering does.
-/

namespace Substrait

attribute [local instance] Boxes.Ambient.none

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

/-- The generated module a function's entry goes to: entries of an area
check in parallel, each in a process of its own. -/
def areaOf (c : Name) : String :=
  match c.componentsRev.head!.toString with
  | "elementary" | "sign" => "Math"
  | "castBigintDouble" | "castDoubleBigint" => "Casts"
  | _ => "Arith"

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
  proofModule := "Sverify.Spark.LiftProof"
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
