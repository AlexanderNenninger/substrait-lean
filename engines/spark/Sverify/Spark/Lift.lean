import Sverify.Spark.Lift.Table

/-!
# The generated lift from Spark SQL (#866 C)

`generate_spark_lift` builds what each Spark function (`SparkFn`) lifts to,
under Spark's semantics. It runs in `python/scripts/lean/RegenLift.lean`
(`poe regen-lift`), which writes each entry it found, with its proof, to
`engines/spark/Sverify/Spark/Lift`, one module per area. A build checks those
modules without searching.
-/

namespace Substrait

/-- The lift table's rows of `substrait-check --lift-table`
(`LiftSurface.Table.rows`), under semantics `"spark"`. -/
def SparkLift.rows : List (List Lean.Json × List Lean.Json) :=
  [LiftSurface.Table.rows liftSpark SparkSem.spark.name SparkFn.all SparkFn.sql
    (SparkFn.refused .spark) SparkAgg.all SparkAgg.sql]

end Substrait
