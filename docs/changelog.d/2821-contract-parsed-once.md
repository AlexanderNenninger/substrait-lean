### Verifying a wide table is 2.5 times faster

The checker parsed a contract request again for each of its analyses. It now parses it once. For Ibis's `describe()` of a 400-column table, the check takes 20 s, down from 51 s, and peaks at 0.58 GB instead of 0.76 GB. The report is the same ([#2821](https://github.com/AlexanderNenninger/substrait-lean/issues/2821)).
