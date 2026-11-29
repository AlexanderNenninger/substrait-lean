### Wide unions run

A chain of `UNION ALL`s, as `a.union(b).union(c)` builds it, ran into Python's recursion limit after a few hundred inputs, in the Ibis front end and in each engine's writer. Sverify now reads and writes such a chain as one union of its inputs, and a union of 1,000 inputs verifies and runs on DuckDB, Polars and Spark. The walks over a plan's JSON keep their own stack, so a plan of any depth is read ([#2769](https://github.com/AlexanderNenninger/substrait-lean/issues/2769)).
