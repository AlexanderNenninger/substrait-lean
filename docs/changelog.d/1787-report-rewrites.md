### `Report.rewrites` says what the checker rewrote

`report.rewrites` gives the rules the checker applied to the plan with the
facts of `requires`, by id such as `distinct_key`, the gate that kept the plan
as written where it gave no rewrite to run, and per engine why its last run took
the plan as written. The report's JSON keeps its `rewrites` and `run_gate`
fields. `to_sql`'s `optimize` is a final name
([#1787](https://github.com/AlexanderNenninger/substrait-lean/issues/1787)).
