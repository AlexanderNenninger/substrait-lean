### Polars runs variances and group_concat over a window

Polars runs `var` and `std` over a window, over the whole partition or a ROWS frame with an offset at both ends, and `group_concat` over such a ROWS frame ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)). Each frame's variance is Polars's grouped `var` of the frame's values. A frame that grows with its partition, from or to its end, is refused on Polars: its values are quadratically many.
