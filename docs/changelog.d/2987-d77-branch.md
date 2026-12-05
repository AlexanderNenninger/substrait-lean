### The checker names each plan's branch of D77

`substrait-check --contract` reports `d77_branch` where the request asks for it
(`"d77_branch": true`): per engine, whether a plan takes D77's
branch (i), the run over the engine's approximate table, or branch (ii), the earlier
statement over its model, with the reasons a plan stays on (ii)
([D77](decisions.md#d77-what-an-engine-runs-and-what-its-soundness-states),
[#2987](https://github.com/AlexanderNenninger/substrait-lean/issues/2987)). Spark's plans take
branch (ii) until #2824's S6.
