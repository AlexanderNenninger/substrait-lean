### sverify-dbt points CURRENT_TIMESTAMP to run_started_at

A model using `CURRENT_TIMESTAMP` (or `now()`, `CURRENT_DATE`) is still refused, since its value differs on every run. The refusal now suggests dbt's `'{{ run_started_at }}'::timestamptz` or a `{{ var() }}`, which dbt compiles to a constant that sverify reads.
