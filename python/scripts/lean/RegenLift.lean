import Sverify.DuckDB.LiftSearch
import Sverify.DuckDB.LiftCache
import Sverify.Spark.LiftSearch

/-!
# Regenerating the lift from DuckDB SQL (`poe regen-lift`)

Runs the lift generator's search (`engines/duckdb/Sverify/DuckDB/LiftSearch.lean`) under each
semantics and writes what it finds, entries and proofs, to
`engines/duckdb/Sverify/DuckDB/Lift/Duckdb` and `Reference`, and Spark's
(`engines/spark/Sverify/Spark/LiftSearch.lean`) to `engines/spark/Sverify/Spark/Lift` and
`Lift/Reference`. A build checks those
modules and never searches; run this when `DuckDB/SQL.lean`, the generator or
the model's functions change (a build that fails in those modules says so).
Not part of the library: `lake build` does not elaborate it.
-/

namespace Substrait

-- DuckDB's black boxes (#1189).
open scoped Substrait.DuckDB

-- The search's budget per candidate: the generated check's under DuckDB's
-- semantics (`DOUBLE * DOUBLE` and `/` split nine double cases), half of it
-- under the reference's.
set_option maxHeartbeats 800000 in
generate_lift liftDuckDB : Semantics.duckdb
  using [FMath.apply, FMath.inDomain, FMath.lo?, FMath.hi?, Option.all, Value.pick, Value.ltB]
  cache liftCache
  writing "engines/duckdb/Sverify/DuckDB/Lift/Duckdb"

set_option maxHeartbeats 400000 in
generate_lift liftReference : Semantics.reference
  using [FMath.apply, FMath.inDomain, FMath.lo?, FMath.hi?, Option.all, Value.pick, Value.ltB]
  cache liftCache
  writing "engines/duckdb/Sverify/DuckDB/Lift/Reference"

-- Spark's lift (#866 C): its profile, no black boxes. The search gets half the
-- generated check's budget, as under the reference: the check also elaborates
-- the statement, and `power` fits the whole of it in the search but not there.
section
attribute [local instance] Boxes.Ambient.none
set_option maxHeartbeats 400000 in
generate_spark_lift liftSpark : SparkSem.spark
  using [FMath.apply, FMath.inDomain, FMath.lo?, FMath.hi?, Option.all, Value.pick, Value.ltB]
  cache sparkLiftCache
  writing "engines/spark/Sverify/Spark/Lift"

-- Under the reference (`semantics="portable"`, #3120).
set_option maxHeartbeats 400000 in
generate_spark_lift liftSparkReference : SparkSem.reference
  using [FMath.apply, FMath.inDomain, FMath.lo?, FMath.hi?, Option.all, Value.pick, Value.ltB]
  cache sparkLiftCache
  writing "engines/spark/Sverify/Spark/Lift/Reference"
end

end Substrait
