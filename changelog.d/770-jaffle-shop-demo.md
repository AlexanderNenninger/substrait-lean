### jaffle_shop in CI

[`dbt/examples/jaffle_shop_ci`](dbt/examples/jaffle_shop_ci/README.md) runs the check action on jaffle_shop: sverify-dbt proves 16 of its 36 tests, uploads its findings as SARIF and lists the proved tests that `dbt build --exclude selector:sverify_proved` skips ([#770](https://github.com/AlexanderNenninger/substrait-lean/issues/770)). The measurement page gets the measured run without the range stopgap: 16 of 36 tests proved, 14 of the project's own 20 ([dbt-measurements](docs/dbt-measurements.md#jaffle_shop-with-source-assumptions)).
