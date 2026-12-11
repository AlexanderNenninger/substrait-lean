### A chain of `INT` sums writes linear SQL on Spark

The written SQL of a chain of 32-bit integer sums computes each narrowed operand
once, below the projection, so its size grows linearly with the chain. Each
narrowing used to repeat its operand four times, so `SELECT 1 + 1 + … + 1` with
ten terms wrote 36 MB of Spark SQL and Spark's parser ran out of heap. It now
writes 4 KB, with the same results and the same overflow errors
([#3298](https://github.com/AlexanderNenninger/substrait-lean/issues/3298)).
