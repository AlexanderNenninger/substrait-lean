### sverify-dbt types sources read from files

A source that dbt-duckdb reads from files (`meta.external_location`) and whose YAML gives no column types now takes its types from the file, as DuckDB reads it. Before, its models were refused for lack of column types. sverify-dbt reads only local files: a URL is still refused, with a pointer to `data_type` ([#3171](https://github.com/AlexanderNenninger/substrait-lean/issues/3171)).
