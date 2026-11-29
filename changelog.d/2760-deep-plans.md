### Deep plans run again

`Report.run` raised `RecursionError` on a plan nested more than about 500 levels deep, such as Ibis's `describe()` of a table with over a hundred columns: the check of the plan's sort keys walked it one Python frame per level. That walk, and the one that lists the tables a plan reads, now keep their own stack ([#2760](https://github.com/AlexanderNenninger/substrait-lean/issues/2760)).
