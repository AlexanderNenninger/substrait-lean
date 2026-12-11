### Changed

- Postconditions, keys and column facts of a plan with an open measure are
  proved on every result the reference allows: a `QUANTILE_CONT` may give any
  double between its neighbours, and a black box any order's value. A bound on
  a median, a key beside an `entropy` and a count's NOT NULL beside a quantile
  stay proved, and `allowed` is true wherever the analysis without window keys
  proves the postcondition.
