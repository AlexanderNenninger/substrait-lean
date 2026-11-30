### An integer literal counts at its own digits in decimal arithmetic

In decimal `+`, `-`, `*` and `%`, an integer literal now counts at its own digits, as DuckDB, Spark and Ibis count it, and any other integer operand still counts as `DECIMAL(19, 0)` (D79). For a `DECIMAL(15, 2)` column `d`, `1 - d` is now `DECIMAL(16, 2)` and `d * (1 - d)` `DECIMAL(32, 4)`, where they were `DECIMAL(22, 2)` and `DECIMAL(38, 4)`. The values are the same.

Recomputes sinks: once, for plans with an integer literal in decimal arithmetic (their plan digest changes); the values are the same. A Delta or Iceberg sink keeps its stored column types: the narrower values cast up into them. A sink created after this change gets the narrower type, and so does a function sink or a `Sink` subclass of your own, which receives the node's types: a column it wrote as `DECIMAL(22, 2)` arrives as `DECIMAL(16, 2)` ([#2643](https://github.com/AlexanderNenninger/substrait-lean/issues/2643)).
