### Spark SQL reads double arithmetic

`sverify_spark`'s SQL front end reads `+`, `-`, `*`, `/` and `%` of `DOUBLE`s and `/` of integers, with Spark's semantics. Each lifts to an entry of Spark's generated lift table, proved in Lean to give what `Profile.spark` computes: NaN, the infinities and the sign of zero included ([#866](https://github.com/AlexanderNenninger/substrait-lean/issues/866)). An integer beside a double widens to the double, as Spark does by type precedence.

A double is read in arithmetic, as a column and as a literal (`1e0`). Comparisons of doubles and doubles as keys (`GROUP BY`, `DISTINCT`, set operations), `CASE`, negation, the aggregates other than `count`, the elementary functions, `power` and the casts are still refused, naming #866. Under `semantics="portable"` the generated constructs are refused: their entries are proved for Spark's semantics only.

Spark SQL now also refuses `a = b < c` and `a <> b < c`, which Spark reads left to right and SQLGlot as `a = (b < c)` (SG-18).
