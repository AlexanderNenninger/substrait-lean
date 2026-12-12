import Sverify.Spark.Lift.Table
import Sverify.Spark.Lift.Reference.Table
import Sverify.Spark.Lift.Guards
import Sverify.Spark.Lift.Reference.Guards

/-!
# The generated lift from Spark SQL (#866 C)

`generate_spark_lift` builds what each Spark function (`SparkFn`) lifts to,
under Spark's semantics (`liftSpark`) and under the reference's
(`liftSparkReference`, `semantics="portable"`, #3120). It runs in
`python/scripts/lean/RegenLift.lean` (`poe regen-lift`), which writes each entry it found,
with its proof, to `engines/spark/Sverify/Spark/Lift` and `Lift/Reference`, one module
per area. A build checks those modules without searching.
-/

namespace Substrait

/-- The generated lift table of the semantics. -/
def SparkLift.table : (s : SparkSem) → SparkLift s
  | .spark => liftSpark
  | .reference => liftSparkReference

/-- The lift tables' rows of `substrait-check --lift-table`
(`LiftSurface.Table.rows`), Spark's semantics first, then the reference's. -/
def SparkLift.rows : List (List Lean.Json × List Lean.Json) :=
  [SparkSem.spark, .reference].map fun s =>
    LiftSurface.Table.rows (SparkLift.table s) s.name SparkFn.all SparkFn.sql (SparkFn.refused s)
      SparkAgg.all SparkAgg.sql

end Substrait
