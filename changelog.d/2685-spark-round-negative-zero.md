### Spark's `round` of `-0.0` is stated

Spark's `ROUND`, `BROUND` and `ROUND(x, d)` give `0.0` for the input `-0.0`, where the reference keeps `-0.0`. The two zeros are one class the reference leaves open (`round_zero_sign`), so Spark's value is within the class and sverify's results do not change: Spark's own function is now written beside its profile and proved equal to it up to the zero's sign, and [the trusted base](../docs/trusted-base.md) lists it in a table of its own ([#2685](https://github.com/AlexanderNenninger/substrait-lean/issues/2685)).
