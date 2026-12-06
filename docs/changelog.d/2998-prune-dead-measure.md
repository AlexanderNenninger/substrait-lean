### Shimmed first, last and lists compute each value once

Where an engine keeps a NULL that sverify's reference skips (`first`, `last`, `array_agg`), the plan sverify writes for it computed the aggregate twice: once natively and once without its NULLs, and read only the second. It now computes only the second, so the written SQL and the engine's plan carry one aggregate fewer for each of these measures, with the same results ([#2998](https://github.com/AlexanderNenninger/substrait-lean/issues/2998)).
