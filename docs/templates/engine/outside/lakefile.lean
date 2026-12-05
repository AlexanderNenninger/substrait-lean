import Lake
open Lake DSL

/-! An engine from outside, as a package of its own: it requires substrait-lean
by git, holds its engine's module (`DummyEngine.lean`, the template
`SubstraitCheckExamples/DummyEngine.lean` copied), and builds a checker over
`builtinEntries ++ [its entry]`. The `Outside engine` workflow
(`.github/workflows/outside-engine.yml`) builds this file with the revision
set to the commit under test. -/

package «dummy-engine»

/-- substrait-lean at a commit; pin a commit or tag. `check_generated` checks
the proofs of substrait-lean's generated lowering and lift entries, as its CI
does; without it a cold build is quicker and takes those entries as proved. -/
require «substrait-lean» from git
  "https://github.com/AlexanderNenninger/substrait-lean" @ "main" with
  NameMap.empty.insert `check_generated "true"

lean_lib DummyEngine

/-- The checker: `substrait-check` with the engine added. -/
@[default_target]
lean_exe «dummy-check» where
  root := `Main
