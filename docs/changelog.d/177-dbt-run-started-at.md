### sverify-dbt points a refused clock function to run_started_at

A model using a clock function that sverify refuses, since its value differs on every run, now gets a refusal that suggests dbt's `'{{ run_started_at }}'::timestamptz` (in UTC), `'{{ run_started_at.date() }}'::date` or a `{{ var() }}`, which dbt compiles to a constant that sverify reads. `random()` and `uuid()` keep sverify's own hint.
