### What an engine runs, and a second branch of its soundness (D77)

An engine runs the plan sverify writes for it: the plan with its aggregate shims and stated sort
placements, its expressions lowered. On Polars and DuckDB, a plan whose lowered expressions reach
only entries exact under Lean's own functions, and whose options each have a basis, now has a
theorem about that run itself: its result is one the engine's approximate table allows
([D77](decisions.md#d77-what-an-engine-runs-and-what-its-soundness-states),
[#2539](https://github.com/AlexanderNenninger/substrait-lean/issues/2539)). Every other plan keeps
the earlier statement about the engine's model. No verdict changes.
