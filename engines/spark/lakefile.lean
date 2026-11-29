import Lake
open Lake DSL

/-! Spark's Lean half (#1189, step 5): its choice table, its shims and their
lemmas, `Profile.spark` and its lowering (the generated entries and the
lemmas they compute with), its `Engine` value, and the lift from Spark's SQL
(its generator and generated entries). It imports only the core, the
analysis and engines-common. A standalone `lake build --wfail` here is the
guard (CI runs it): inside the root workspace an import of another engine's
module would resolve. -/

/-- `check_generated`, as in the root lakefile: `lake -R
-Kcheck_generated=true build` here, or the root's own option, which it passes
on (`require … with`), checks the generated entries' proofs; a plain build
takes them as proved (`engines/Sverify/Engines/Generated.lean`). -/
def checkGenerated : Bool := get_config? check_generated == some "true"

package «sverify-spark»

require «sverify-core» from "../../core"
require «sverify-analysis» from "../../analysis"
require «sverify-engines» from "../../engines"

@[default_target]
lean_lib SverifySpark where
  roots := #[`Sverify.Spark]

/-- The generated lowering and lift, which `check_generated` applies to. Declared after
`SverifySpark`: Lake gives a module to the last library that contains it. -/
lean_lib SverifySparkGenerated where
  roots := #[]
  globs := #[.submodules `Sverify.Spark.LoweringOn, .submodules `Sverify.Spark.Lift]
  leanOptions := #[⟨`weak.substrait.checkGenerated, checkGenerated⟩]
