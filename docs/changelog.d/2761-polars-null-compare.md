### Polars: a comparison with NULL no longer raises on the streaming engine

Sverify now writes a comparison whose operand is NULL on every row as a NULL
literal on Polars. Polars rewrote `x == NULL` into a form its streaming engine
rejects with 2 to 4 threads (`ShapeError: zip node received non-equal length
inputs`), so such a plan could fail on small machines
([#2761](https://github.com/AlexanderNenninger/substrait-lean/issues/2761),
[upstream/bugs/PL-24.json](upstream/bugs/PL-24.json)).
