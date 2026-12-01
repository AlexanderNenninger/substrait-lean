### `engines.plan.to_sql` always writes the checks; rewritten SQL names its preconditions

- `sverify.engines.plan.to_sql` no longer takes `guards=` or `unchecked=`. It writes every run-time check, so SQL without them never leaves a run that checks the preconditions on its data. `Report.run` still drops checks where a proof allows it.
- `Report.to_sql(optimize=True)` starts the SQL with a comment naming each precondition the rewrite reads, as `requires` states it. There's no comment where the rewrite reads none ([#2643](https://github.com/AlexanderNenninger/substrait-lean/issues/2643)).
