### Wide tables run with assumed preconditions

The check a run makes of its assumed preconditions joined one row per check in a chain, one level per check, and a table of a few hundred columns (Ibis's `describe` of 400 columns has about 800 checks) overflowed Python's recursion limit in the writers. The checker now joins them as a balanced tree, as deep as the logarithm of their number, with the same row in the same column order ([#2769](https://github.com/AlexanderNenninger/substrait-lean/issues/2769)).
