### Polars runs more decimal products without guards

A plan that multiplies decimals runs on Polars without its guards where the declared types bound the product below 2¹²⁶, the most Polars's 128-bit product holds exactly. Ten of the TPC-H and TPC-DS contracts in the catalogue run guard-free on Polars now, among them TPC-H Q3, Q5, Q6 and Q10 ([#2643](https://github.com/AlexanderNenninger/substrait-lean/issues/2643)). A product whose operands the types do not bound, such as one that reads a decimal `AVG`, keeps its guards.
