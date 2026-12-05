### Engine template as an outside package

The engine template has a package around it,
[`templates/engine/outside/`](templates/engine/outside/): a lakefile that
requires substrait-lean by git and a `Main.lean` that builds a checker over
the built-in engines and the template's. A workflow builds it outside the
workspace on pushes to `main` that change a Lean input, weekly and by hand, so
an engine from outside can copy a package that builds
([Engine profiles from outside](engine-profiles.md#engine-profiles-from-outside), #2978).
