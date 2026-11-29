"""Polars 2.1.0: `str.slice` and the pad-and-slice composition for `substr` (ruling 286
amendment B, L1-L4).

Run: python substr_pad_slice.py

1. Polars's own `str.slice(o, n)` against the profile's statement of it in reference
   operations, `Text.substrWrap(s, o + 1 if o >= 0 else o, n)`: zero-based code points,
   a negative offset from the end, both ends clamped.
2. The composed template for the reference's `substr(s, a, n)` (one-based, a start left
   of the string cuts the window), against `Text.substr`:
   NULL where `s` or `a` is NULL; `a >= 1`: `slice(s, a - 1, n)`; `a <= 1 - n`: `''`; else
   `slice(slice(concat(repeat('x', c), s), 0, n), c)` with
   `c = 0 if a >= 1 else 0 if a <= 1 - n else 1 - a`, clamped on every row (L1).
   With no length, `a <= 0` gives `s`.
Over `a` from `-n - 2` to `2`, one very negative `a`, strings shorter and longer than `n`,
non-ASCII text (a two-byte, a four-byte and a combining character), `''`, and NULL `s` and
`a`; in-memory and streaming. Prints the mismatches and the counts."""

import polars as pl

STRINGS = ["", "a", "ab", "abcdef", "héllo", "éx", "日本語テキスト", "🇩🇪z", None]
LENGTHS = [0, 1, 2, 4, 7, None]


def substr(s, a, n):
    """`Text.substr`: the window [a - 1, a - 1 + n) of the code points, clamped."""
    if s is None or a is None:
        return None
    cs = list(s)
    lo = max(a - 1, 0)
    hi = max(a - 1 + n, 0) if n is not None else len(cs)
    return "".join(cs[lo:hi]) if hi > lo else ""


def substr_wrap(s, a, n):
    if s is None or a is None:
        return None
    return substr(s, a + len(s) + 1 if a < 0 else a, n)


def composed(s: pl.Expr, a: pl.Expr, n):
    null = s.is_null() | a.is_null()
    if n is None:
        return pl.when(null).then(None).when(a >= 1).then(s.str.slice(a - 1)).otherwise(s)
    c = pl.when(a >= 1).then(0).when(a <= 1 - n).then(0).otherwise(1 - a)
    padded = pl.lit("x").repeat_by(c).list.join("") + s
    w = padded.str.slice(0, n)
    return (
        pl.when(null)
        .then(None)
        .when(a >= 1)
        .then(s.str.slice(a - 1, n))
        .when(a <= 1 - n)
        .then(pl.lit(""))
        .otherwise(w.str.slice(c))
    )


def main() -> None:
    print("polars", pl.__version__)
    for engine in ("in-memory", "streaming"):
        slice_rows = slice_bad = comp_rows = comp_bad = 0
        for n in LENGTHS:
            starts = list(range(-(n or 3) - 2, 3)) + [-(2**31), None]
            rows = [(s, a) for s in STRINGS for a in starts]
            df = pl.DataFrame(
                {"s": [r[0] for r in rows], "a": [r[1] for r in rows]},
                schema={"s": pl.String, "a": pl.Int64},
            )
            out = (
                df.lazy()
                .select(
                    sl=pl.col("s").str.slice(pl.col("a"), n),
                    co=composed(pl.col("s"), pl.col("a"), n),
                )
                .collect(engine=engine)
            )
            for (s, a), sl, co in zip(rows, out["sl"], out["co"], strict=True):
                if a is not None and a > -(2**31):
                    slice_rows += 1
                    want = substr_wrap(s, a + 1 if a >= 0 else a, n)
                    if sl != want:
                        slice_bad += 1
                        print(f"[{engine}] slice({s!r}, {a}, {n}) = {sl!r}, model {want!r}")
                comp_rows += 1
                want = substr(s, a, n)
                if co != want:
                    comp_bad += 1
                    print(f"[{engine}] composed({s!r}, {a}, {n}) = {co!r}, substr {want!r}")
        print(
            f"[{engine}] slice: {slice_rows} rows, {slice_bad} mismatches; "
            f"composed: {comp_rows} rows, {comp_bad} mismatches"
        )


if __name__ == "__main__":
    main()
