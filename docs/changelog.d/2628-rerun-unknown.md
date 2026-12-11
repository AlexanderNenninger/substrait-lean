### A rerun needs a statement at every option

The rerun check (`reproducible=`, and a sink's default) now refuses a plan on an engine whose entry says nothing about what two runs give at an option the plan reads (`rerun_unknown`), and on an engine sverify has no profile of. Before, such an option was met on a test. The built-in engines state every option the catalogue reads, and a test keeps it so. An engine package of its own adds its statements to its entry ([#2628](https://github.com/AlexanderNenninger/substrait-lean/issues/2628)).
