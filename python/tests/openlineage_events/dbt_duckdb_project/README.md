# dbt-duckdb project for the OpenLineage tests

A project of two models over a seed, with two tests. `events.jsonl` holds the
events `dbt-ol` emitted for it; the tests read it. To record it again, from this directory:

```bash
# skip: records the events with the latest dbt and openlineage-dbt
export DBT_PROFILES_DIR=$PWD OPENLINEAGE_CONFIG=$PWD/openlineage.yml
rm -f events.jsonl
uvx --with dbt-duckdb --from dbt-core dbt docs generate
uvx --with dbt-duckdb --with openlineage-dbt --from openlineage-dbt dbt-ol build --consume-structured-logs
```

Then replace the local path in the `COPY` statement of the seed with `/project`,
and delete `target/`, `logs/` and `shop.duckdb`. `dbt docs generate` writes `catalog.json`,
which dbt-ol reads for the `schema` facets.
