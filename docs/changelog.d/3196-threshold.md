### Checks that let some rows fail

- `sv.threshold(cond, passes=[...])` states a check with a threshold on its
  failing rows (Great Expectations' `mostly`, Soda's `*_count` and
  `*_percent`, dbt's `error_if` and `warn_if`) by its strict condition:
  `ensures` proves it by proving `cond`, and `requires` refuses it
  ([#3196](https://github.com/AlexanderNenninger/substrait-lean/issues/3196)).
- `sverify.odcs.read` reads a rule with a threshold other than 0, or with
  `unit: percent`, as `sv.threshold`, where it listed it in `unread`. A rule
  that fails even when no row breaks it, such as `mustNotBeBetween: [0, 5]`
  on a count, stays unread.
- sverify-dbt proves a test with `error_if` or `warn_if` by its strict
  condition, and no longer proves one that fails with no failing row
  (`error_if: "< 5"`).
