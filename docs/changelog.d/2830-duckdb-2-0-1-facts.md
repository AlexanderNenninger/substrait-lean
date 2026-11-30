### DuckDB 2.0.1's facts are probed on 2.0.1

DuckDB 2.0.1 is one of the versions `semantics="duckdb"` was probed at, as in 0.9.0, so a run on it gives no `EngineVersionWarning`. The arithmetic, cast and aggregate facts that held only 2.0.0's evidence now hold 2.0.1's too: 23 replayed as recorded and 9 probed afresh ([#2827](https://github.com/AlexanderNenninger/substrait-lean/issues/2827)). DuckDB 2.0.1's own `fsum` and `favg` use Neumaier's summation (`duckdb-fsum-infinity`). Sverify writes neither, so no plan's result changes.
