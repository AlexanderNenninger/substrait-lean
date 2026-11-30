### Ibis: a rounded decimal constant in `fill_null`, `coalesce` or `ifelse` is refused with a reason

`floor`, `ceil` and `round` of a decimal constant have no precision in Ibis. As a branch of `fill_null`, `coalesce`, `ifelse` or `cases`, they made sverify raise a `TypeError`. The step is now refused with a message that says to cast the value to `DECIMAL(p, s)` ([#2691](https://github.com/AlexanderNenninger/substrait-lean/issues/2691)).
