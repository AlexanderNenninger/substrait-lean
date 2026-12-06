### Spark's ordered `first`, `last` and `array_agg` name the writer's sort

Spark's SQL for an ordered `first`, `last` or `array_agg` sorts the collected
rows itself, and no proof covers that sort. The report now lists it as the
`writer_sort` shim, so a plan with one of these aggregates is class `shim` on
Spark, not `exact`
([#2824](https://github.com/AlexanderNenninger/substrait-lean/issues/2824),
[trusted base](trusted-base.md#trusted)). The label covers every `first`, `last`
and `array_agg` on Spark, ordered or not. Verdicts and results are unchanged.
