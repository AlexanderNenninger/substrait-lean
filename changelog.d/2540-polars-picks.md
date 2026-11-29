### Polars runs group_concat, first and last

Polars runs `group_concat`, ordered or not, and `first` and `last` with or without an order, so also `arbitrary` and `distinct(on=)`; `argmin` and `argmax` stay refused there for now ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)).
