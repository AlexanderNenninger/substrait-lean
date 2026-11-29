### `to_substrait` makes each double operation canonical once

`Report.to_substrait()` wrote ST-4's canonical form (`if is_nan(y) then NaN else y`, with `y = x + 0.0`) seven times around each double operation of a plan with shims, where once gives the same values: an exported `x * 1.5` was 7,585 bytes of relations, and is 1,725 now ([#2743](https://github.com/AlexanderNenninger/substrait-lean/issues/2743)).
