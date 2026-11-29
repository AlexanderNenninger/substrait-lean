### Polars's `substring` comes from the proved lowering

On Polars, `substring(s, a, n)` is now a template the Lean build proves gives the
reference's value (`Polars.substrWrap_agree`, `Polars.substrLeft_agree`), written over
Polars's own `str.slice`, which counts code points from 0. A start left of the string
with `negative_start = LEFT_OF_BEGINNING` pads the string and slices twice. The
hand-written position rewrite is gone, and substring runs faster on Polars. A constant
length of `2³²` or more, or more than `2³¹` with `LEFT_OF_BEGINNING`, is refused when the
plan is lowered ([#2586](https://github.com/AlexanderNenninger/substrait-lean/issues/2586)).
