"""Polars 2.1.0: the zero sign of its own `round(d, mode='half_away_from_zero')` and of
sverify's rendering (`lowering.round_to`), in-memory and streaming (ruling 292, G1 and G4).

Run: python round_digits_zero_sign.py

At ruling 292's inputs (-0.0, 2), (-0.004, 2), (-4.0, -1) and (0.0, 2), and at (-0.4, 0),
(-5e-324, 22) and (-0.49999999999999994, 0). The sign is
read with `math.copysign`. Polars rounds to no negative digits: its own call raises there."""

import math

import polars as pl

from sverify_polars import lowering

CASES = [
    (-0.0, 2),
    (-0.004, 2),
    (-4.0, -1),
    (0.0, 2),
    (-0.4, 0),
    (-5e-324, 22),
    (-0.49999999999999994, 0),
    (2.675, 2),
]


def show(v: object) -> str:
    if isinstance(v, float):
        return f"{v!r} ({'-' if math.copysign(1.0, v) < 0 else '+'})"
    return repr(v)


def main() -> None:
    print("polars", pl.__version__)
    for engine in ("in-memory", "streaming"):
        for x, k in CASES:
            df = pl.DataFrame({"x": [x]}).lazy()
            try:
                v = df.select(pl.col("x").round(k, mode="half_away_from_zero")).collect(
                    engine=engine
                )
                native = show(v.item())
            except Exception as e:  # noqa: BLE001 - the refusal is the observation
                native = f"raises {type(e).__name__}"
            w = lowering.round_to(pl.col("x"), k)
            written = "refused" if w is None else show(df.select(w).collect(engine=engine).item())
            print(f"[{engine}] round({x!r}, {k}): native {native}, written {written}")


if __name__ == "__main__":
    main()
