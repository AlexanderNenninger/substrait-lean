"""Checker time for long `IN` lists, by stage (#1902).

`x IN (...)` is a left-nested chain of `OR`s. For each list length and for
repeated (3 values) and distinct literals, this times `sverify.verify` of a
filter with the proof cache off, by stage (`sverify._stages`), then the
captured `--contract` request alone, as one `substrait-check --contract`
process (median of `--repeat`, process start included). A `verify` that
raises reports the exception's name as its verdict, and its request is still
timed. A case that takes
longer than `--timeout` seconds is reported as such.

    uv run python python/scripts/bench/bench_in_list.py 100 1000 10000
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time

CASE = """
import json, sys, time
import ibis
import sverify as sv
from sverify import _stages, contracts

n, kind, out = int(sys.argv[1]), sys.argv[2], sys.argv[3]
lits = [f"v{i % 3}" if kind == "repeated" else f"v{i}" for i in range(n)]
t = ibis.table({"s": "string", "a": "int64"}, name="t")
seen = []
run = contracts.run_checker
def keep(flags, stdin):
    if flags == ("--contract",):
        seen.append(stdin)
    return run(flags, stdin)
contracts.run_checker = keep
start = time.perf_counter()
with _stages.timing() as tm:
    try:
        verdict = str(sv.verify(t.filter(t.s.isin(lits))).verdict)
    except Exception as e:
        verdict = type(e).__name__
total = time.perf_counter() - start
with open(out, "w", encoding="utf-8") as f:
    stages = tm.to_json()["seconds"]
    json.dump({"total": total, "stages": stages, "verdict": verdict, "requests": seen}, f)
"""


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("sizes", nargs="+", type=int)
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--timeout", type=float, default=600)
    args = p.parse_args()
    env = dict(os.environ, SVERIFY_CACHE="off")
    from sverify._checker import _checker_file

    checker = str(_checker_file())
    print(
        "n,kind,verify_s,lift_s,checker_s,plan_s,contract_request_s,request_bytes,verdict",
        flush=True,
    )
    for n in args.sizes:
        for kind in ("repeated", "distinct"):
            with tempfile.TemporaryDirectory() as d:
                out = os.path.join(d, "out.json")
                try:
                    subprocess.run(
                        [sys.executable, "-c", CASE, str(n), kind, out],
                        env=env,
                        check=True,
                        timeout=args.timeout,
                    )
                except subprocess.TimeoutExpired:
                    print(f"{n},{kind},>{args.timeout:.0f},,,,,,timeout", flush=True)
                    continue
                with open(out, encoding="utf-8") as f:
                    r = json.load(f)
            st = r["stages"]
            times, size = [], 0
            for req in r["requests"][:1]:
                size = len(req)
                with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".json") as f:
                    f.write(req)
                    f.flush()
                    for _ in range(args.repeat):
                        start = time.perf_counter()
                        subprocess.run(
                            [checker, "--contract", f.name], capture_output=True, check=True
                        )
                        times.append(time.perf_counter() - start)
            req_s = f"{statistics.median(times):.3f}" if times else ""
            print(
                f"{n},{kind},{r['total']:.3f},{st.get('lift', 0):.3f},{st.get('checker', 0):.3f},"
                f"{st.get('plan', 0):.3f},{req_s},{size},{r['verdict']}",
                flush=True,
            )
            print(json.dumps(st), file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
