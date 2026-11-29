# syntax=docker/dockerfile:1
# The sverify container image (#770 item 4): sverify with DuckDB, Delta Lake
# and Iceberg on a slim Python, for CI and for refreshes run as in-cloud jobs
# (templates/pipelines/scripts/cloud-job.sh). The wheel bundles the checker,
# so the image adds nothing to the release.
#
#   docker build --build-arg VERSION=0.9.0 --tag sverify docker
#
# pip takes wheels in docker/wheels/ before PyPI: the Wheels workflow's
# `image` job builds the image from its own wheels and smoke-tests it, and
# pushes nothing. The registry and the name are the maintainer's (#770).
ARG PYTHON=3.12
FROM python:${PYTHON}-slim
ARG VERSION
RUN --mount=type=bind,source=wheels,target=/wheels \
    test -n "$VERSION" || { echo "set --build-arg VERSION" >&2; exit 1; }; \
    pip install --no-cache-dir --disable-pip-version-check --find-links /wheels \
      "sverify[delta,iceberg,duckdb]==$VERSION" \
    && useradd --create-home --uid 1000 sverify
ENV PYTHONUNBUFFERED=1
USER sverify
WORKDIR /work
CMD ["sverify", "--help"]
