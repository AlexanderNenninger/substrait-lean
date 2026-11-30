import Lake
open Lake DSL

/-! Polars's Lean half (#1189, step 5): its choice table, its shims and their
lemmas, `Profile.polars` and its lowering (the generated entries and the
lemmas they compute with), and its `Engine` value. It imports only the core,
the analysis and engines-common. A standalone `lake build --wfail` here is
the guard (CI runs it): inside the root workspace an import of another
engine's module would resolve. -/

/-- `check_generated`, as in the root lakefile: `lake -R
-Kcheck_generated=true build` here, or the root's own option, which it passes
on (`require … with`), checks the generated entries' proofs; a plain build
takes them as proved (`engines/Sverify/Engines/Generated.lean`). -/
def checkGenerated : Bool := get_config? check_generated == some "true"

package «sverify-polars»

require «sverify-core» from "../../core"
require «sverify-analysis» from "../../analysis"
require «sverify-engines» from "../../engines"

@[default_target]
lean_lib SverifyPolars where
  roots := #[`Sverify.Polars]

/-- The generated lowering, which `check_generated` applies to. Declared after
`SverifyPolars`: Lake gives a module to the last library that contains it. -/
lean_lib SverifyPolarsGenerated where
  roots := #[]
  globs := #[.submodules `Sverify.Polars.LoweringOn]
  leanOptions := #[⟨`weak.substrait.checkGenerated, checkGenerated⟩]
