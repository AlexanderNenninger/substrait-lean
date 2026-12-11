### A raise DuckDB adds is an error under `semantics="duckdb"`

- Under `semantics="duckdb"`, a plan that reads an option where DuckDB may
  raise and the reference does not gets an error of kind `own_raise`, which
  names the option: `MIN % -1`, a shift out of range, a degenerate variance,
  a month interval on a time. The verdict is unproved until the plan rules
  it out. Before, PROVED rested on the reference's errors alone, which do
  not list these
  ([#3086](https://github.com/AlexanderNenninger/substrait-lean/issues/3086)).
- A query lifted from DuckDB's SQL already carries `MIN % -1` as a guard,
  which a bound or a literal divisor discharges, so it gets no `own_raise`
  there.
