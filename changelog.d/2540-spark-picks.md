### Spark runs first, last and ordered lists

Spark runs `first` and `last`, with or without an order, so also `arbitrary` and `distinct(on=)`, and `collect` with an order; `argmin` and `argmax` stay refused there for now ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)).
