"""Polars 2.1.0: `round(x, d)` past the generated entry's `0 ≤ d ≤ 22`, against the
reference's `FloatCode.roundTo` (`core/Sverify/Core/FloatArith.lean`), in-memory and
streaming (polars-round-digits, #2586).

Run: python round_digits_range.py

The reference is computed as Lean computes it: IEEE doubles, C's `pow` for `10^|d|` and
C's `round` (halves away from zero), which Lean's `Float.pow` and `Float.round` call. The
script first checks it against `roundTo`'s `#guard`s.

- `d ≥ 0`: Polars's `round(d, mode='half_away_from_zero')` on 3,287 doubles (edge values,
  ties, subnormals, each third power of ten, random bit patterns), compared bit for bit, a
  zero's sign apart (`round_digits_zero_sign.py`). Polars multiplies by `10.0.powi(d)`
  (`polars-ops/src/series/ops/round.rs`), so it is checked against a model of `powi`,
  square and multiply: the digits where Polars differs are those where that model's
  `10^d` is not C's `pow(10, d)`.
- `d < 0`: Polars's call raises. A template's `(x / 10^|d|).round() · 10^|d|` meets PL-3
  (polars-double-scalar-divisor), so each divisor expression a template could write is
  checked against IEEE's `x / m`."""

import ctypes
import math
import random
import struct

import polars as pl

LIBM = ctypes.CDLL(None)
LIBM.pow.restype = LIBM.round.restype = ctypes.c_double
LIBM.pow.argtypes = [ctypes.c_double, ctypes.c_double]
LIBM.round.argtypes = [ctypes.c_double]


def same(a: float, b: float) -> bool:
    return struct.pack("<d", a) == struct.pack("<d", b) or (math.isnan(a) and math.isnan(b))


def reference(d: int, x: float) -> float:
    """`FloatCode.roundTo d`, a zero's sign included."""
    if math.isnan(x) or math.isinf(x):
        return x
    if d < -308:
        return 0.0
    if x == 0:
        return x
    m = LIBM.pow(10.0, float(abs(d)))
    r = LIBM.round(x * m) / m if d >= 0 else LIBM.round(x / m) * m
    if math.isnan(r) or math.isinf(r):
        return x
    return 0.0 if r == 0 else r


def powi(a: float, n: int) -> float:
    """Rust's `f64::powi`, as compiler-rt's `__powidf2` computes it: square and multiply."""
    r = 1.0
    while n:
        if n & 1:
            r *= a
        n >>= 1
        a *= a
    return r


GUARDS = [
    ((-1, 42.0), 40.0), ((-2, 42.0), 0.0), ((-1000, 42.0), 0.0),
    ((-5, 521924.88982515107), 500000.0), ((2, 42.123), 42.12), ((0, 2.5), 3.0),
    ((400, 5e-324), 5e-324), ((308, 5e-324), 0.0), ((-309, 1e308), 0.0),
    ((-308, 1e308), 1e308), ((-308, 1.5e308), 1.5e308), ((-308, 5e307), 1e308),
    ((2, -0.004), 0.0), ((-1, -4.0), 0.0), ((1, 1.5e308), 1.5e308),
]  # fmt: skip


def inputs() -> list[float]:
    rng = random.Random(2586)
    xs = [0.5, 2.5, -2.5, 1.005, 2.675, 0.285, 0.125, 1835.665, 7.0, 1e308, -1e308, 1.5e308,
          5e-324, -5e-324, 2.2250738585072014e-308, 1e-310, 1e-300, 1e-320, 123.456, -0.04,
          0.1, 1 / 3]  # fmt: skip
    for e in range(-324, 309, 3):
        for _ in range(6):
            if e > -308:
                x = rng.uniform(1, 10) * 10.0**e
            else:
                x = rng.uniform(1, 10) * 5e-324 * 10 ** (e + 323)
            xs.append(x if rng.random() < 0.5 else -x)
    for _ in range(2000):
        xs.append(struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0])
    return [x for x in xs if math.isfinite(x)]


def ranges(ds: list[int]) -> str:
    out, start = [], None
    for k, d in enumerate(ds):
        start = d if start is None else start
        if k + 1 == len(ds) or ds[k + 1] != d + 1:
            out.append(f"{start}" if start == d else f"{start}–{d}")
            start = None
    return ", ".join(out)


def main() -> None:
    bad = [(a, reference(*a), w) for a, w in GUARDS if not same(reference(*a), w)]
    assert not bad, bad
    xs = inputs()
    print(f"reference reproduces roundTo's {len(GUARDS)} #guards; {len(xs)} inputs")

    differ, zero_signs = [], 0
    for d in range(400):
        got = {}
        for engine in ("in-memory", "streaming"):
            lf = pl.LazyFrame({"x": xs}).select(pl.col("x").round(d, mode="half_away_from_zero"))
            got[engine] = lf.collect(engine=engine)["x"].to_list()
        assert all(map(same, got["in-memory"], got["streaming"])), d
        wrong = [(x, g) for x, g in zip(xs, got["streaming"], strict=True)
                 if not same(g, reference(d, x))]  # fmt: skip
        real = [(x, g) for x, g in wrong if not (g == 0 and reference(d, x) == 0)]
        zero_signs += len(wrong) - len(real)
        if real:
            differ.append(d)
            if d in (33, 300, 309, 325):
                x, g = real[0]
                print(f"  d={d}: {len(real)} inputs differ, e.g. {x!r} gives {g!r}, "
                      f"the reference {reference(d, x)!r}")  # fmt: skip
    print("d ≥ 0, streaming = in-memory on every d")
    print(
        "  equal to the reference (but a zero's sign):",
        ranges([d for d in range(400) if d not in differ]),
    )
    model = [d for d in range(300) if powi(10.0, d) != LIBM.pow(10.0, float(d))]
    print("  differ:", ranges(differ))
    print("  below 300 the digits that differ are those where powi(10, d) != pow(10, d):",
          [d for d in differ if d < 300] == model)  # fmt: skip

    print("d < 0: Polars's own round raises:", end=" ")
    try:
        pl.select(pl.lit(123.0).round(-1))
    except OverflowError as e:
        print(type(e).__name__, e)
    for m in (10.0, 1e5, 1e22, 1e100, 1e308):
        forms = {
            "pl.lit(m)": pl.lit(m),
            "pl.when(...).then(pl.lit(m))": pl.when(pl.col("x").is_null())
            .then(pl.lit(m))
            .otherwise(pl.lit(m)),
            "pl.repeat(m, pl.len())": pl.repeat(m, pl.len()),
            "pl.col('x') * 0 + m": pl.col("x") * 0 + m,
        }
        for name, f in forms.items():
            for engine in ("in-memory", "streaming"):
                q = pl.LazyFrame({"x": xs}).select(pl.col("x") / f).collect(engine=engine)
                wrong = sum(not same(a, x / m) for a, x in zip(q["x"], xs, strict=True))
                print(f"  x / ({name}), m = {m:g}, {engine}: {wrong} of {len(xs)} differ from IEEE")


if __name__ == "__main__":
    main()
