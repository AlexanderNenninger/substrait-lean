### DuckDB's decimal-to-integer cast comes from the proved lowering

DuckDB's `CAST` of a decimal to an integer rounds half away from zero, and the
reference truncates. Sverify's DuckDB SQL writes `CAST(trunc(x) AS BIGINT)` as
before, but it now comes from a template the Lean build proves gives the
reference's value at every scale (`Lowering.dtrunc_agree`), so the cast leaves
DuckDB's list of unproved natives, which is now empty. A decimal narrowed to a
smaller integer checks its range on the 128-bit value (`HUGEINT`) before the
cast ([#2572](https://github.com/AlexanderNenninger/substrait-lean/issues/2572)).
