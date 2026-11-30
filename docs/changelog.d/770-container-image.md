### A Dockerfile for a sverify image

`distribution/docker/Dockerfile` builds an image with sverify and the `delta`, `iceberg` and `duckdb` extras on a slim Python, for CI and in-cloud refresh jobs; the Wheels workflow builds and checks it on each run that builds wheels, and no registry publishes it yet ([how-to](docs/how-to-install.md#container-image), [#770](https://github.com/AlexanderNenninger/substrait-lean/issues/770)).
