### Wrong rows from Polars runs of chained joins and windows

- A Polars run of a plan with three or more chained left joins could give a
  right table's values to the wrong rows, with a proved verdict; semi and anti
  joins over such a chain could keep the wrong rows. This affected 0.10.0,
  where the result needs no order. Run such plans again
  ([#3072](https://github.com/AlexanderNenninger/substrait-lean/issues/3072)).
- A Polars run with several `STRING_AGG` or variance windows over rows that
  tie on the window's order could give a row another row's values, with or
  without a join. Run these again too.
- Sinks written by 0.10.0 are recomputed for you: the first refresh after the
  upgrade recomputes every incremental sink once, on every engine and not only
  Polars, and names #3072 as the reason.
