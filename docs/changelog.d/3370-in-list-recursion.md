### Long `IN` lists no longer overflow Python's recursion limit

The checker wrote `x IN (...)` back as a chain of `OR`s nested a level per
value, and decoding that answer raised `RecursionError` from 3,000 values on.
It now writes the list as the one flat `singularOrList` it read, and the Polars
engine reads it
([#3370](https://github.com/AlexanderNenninger/sverify/issues/3370)).
