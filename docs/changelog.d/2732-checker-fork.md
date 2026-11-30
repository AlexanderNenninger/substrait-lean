### The checker process is safe across `fork` and a rebuild in place

A process forked from one that has used sverify (`multiprocessing` with the `fork` start method, the default on Linux up to Python 3.13) starts its own `substrait-check` process, where it used to share its parent's pipes and could read the parent's answers. A child's exit no longer stops its parent's checker. A checker rebuilt in place while a Python process runs gets a new process and no answers remembered from the old build ([#2732](https://github.com/AlexanderNenninger/substrait-lean/issues/2732)).
