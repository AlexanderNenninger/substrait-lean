### Spark's double-to-integer casts come from the proved lowering

Spark's `CAST` and `TRY_CAST` of the double 2⁶³ to `BIGINT` give 2⁶³ − 1 under
ANSI, where the reference raises or gives NULL. Sverify's Spark SQL now writes
these casts from the generated lowering table. The Lean build proves that its
template matches the reference: it raises (or gives NULL) at 2⁶³ and above, and
at the double just below −2⁶³ and lower, before the cast. The range check that
the Python writer used to do is gone. Every out-of-range value reports
sverify's `badCast` error, never Spark's own (#2630).
