"""What confirming a suggestion costs (#663): the postconditions each proof
run is given, and the wall time of `verify`, for one unproved postcondition
with a suggestion among eleven proved ones.

    uv run python python/scripts/bench/bench_confirm_suggestions.py LABEL
"""

import sys
import time

import ibis
from ibis import _

import sverify as sv
from sverify import contracts

T = ibis.table({"x": "!int64", "y": "!int64"}, name="t")
EXPR = T.select(d=T.x * 2, e=T.y)
REQUIRES = {"t": [_.x >= 0, _.x < 1000, _.y >= 0, _.y < 1000]}
ENSURES = [_.d <= 100, *(_.e >= -k for k in range(1, 12))]


def main(label: str) -> None:
    sent: list[int] = []
    once = contracts._verify_once

    def counting(transform, requires, ensures, *args, **kwargs):
        sent.append(len(ensures))
        return once(transform, requires, ensures, *args, **kwargs)

    contracts._verify_once = counting
    report = sv.verify(EXPR, requires=REQUIRES, ensures=ENSURES)
    contracts._verify_once = once
    assert [n.label for n in report.ensures[0].needs] == ["(_.x < 51)"]
    print(f"{label}: postconditions per proof run {sent}")
    times = []
    for _run in range(7):
        start = time.perf_counter()
        sv.verify(EXPR, requires=REQUIRES, ensures=ENSURES)
        times.append(time.perf_counter() - start)
    times.sort()
    print(f"{label}: median {times[3]:.3f} s, min {times[0]:.3f} s")


if __name__ == "__main__":
    main(sys.argv[1])
