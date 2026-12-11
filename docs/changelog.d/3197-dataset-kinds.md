### Checks on a dataset as a whole

- `sv.DATASET_KINDS` lists the checks sverify refuses because they hold of a
  dataset as a whole, not of each row: aggregate statistics, row-count lower
  bounds, freshness against the clock and metrics of another dataset, each
  with a reason code
  ([#3197](https://github.com/AlexanderNenninger/substrait-lean/issues/3197)).
- `sverify.odcs.read` refuses such a rule with its kind named, and its
  `Unread` carries the code as `kind`.
- sverify-dbt leaves such a test not checked with its kind named, and the
  code as `TestResult.reason`. It now names the kind of dbt-expectations'
  statistics (`expect_column_mean_to_be_between`, quantiles, distinct counts)
  and freshness tests, where it said it had no mapping.
