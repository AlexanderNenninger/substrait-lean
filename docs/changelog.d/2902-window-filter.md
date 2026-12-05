### A window measure's NULL skip is written into the plan

The checker now writes a window `first` or `last` that skips NULLs with the window function's
own `null_handling: IGNORE_NULLS` option, and reads it back. DuckDB's writer adds `IGNORE NULLS`
only where the plan states it, where before it added it to every window `first` and `last`
([#2902](https://github.com/AlexanderNenninger/substrait-lean/issues/2902)). The written SQL of
a verified plan is unchanged, and DuckDB's `agg.first` row is proved again.
