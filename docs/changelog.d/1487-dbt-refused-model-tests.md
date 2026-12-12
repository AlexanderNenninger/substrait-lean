### sverify-dbt counts the tests of a refused model

`sverify-dbt check` lists the tests of a model it refuses before reading them as not checked: a Python model, a model with no compiled SQL, one whose input it cannot read, and one DuckDB cannot plan. Before, those tests were missing from the result and its summary, so a project's test count came out low ([#1487](https://github.com/AlexanderNenninger/sverify/issues/1487)).
