### Polars's `strpos` comes from the proved lowering

On Polars, sverify now writes `strpos` from the generated lowering table, as one
more than the characters before the first match. The characters come from the
first part of `str.split`, through a new internal function, `sverify_split_first`.
The Lean build proves this equals the reference's position at every input,
non-ASCII text included. Polars's `str.find`, which counts bytes from 0, is no
longer called, and the hand-written `strpos_chars` translation is gone. DuckDB
lowers the internal function with `split_part`, and Spark refuses it; no frontend
produces it (#2586).
