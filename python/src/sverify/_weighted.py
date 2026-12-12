"""Weighted tables: bags of rows as Arrow tables, for incremental views (#173).

Internal: not part of sverify's public API.

A weighted table is an Arrow table with the rows' columns and a last column
`WEIGHT` (int64): the number of copies of the row, negative for a change that
deletes them. Rows are equal as the model compares them (`row_key`): one NaN,
equal to itself, and `-0.0` equal to `0.0`; lists and structs compare by
their elements. DuckDB groups rows that way, in process and without copying
the Arrow data; pyarrow's `group_by` does not (it keeps `-0.0` apart and
refuses list keys).

The grouping only finds which rows are equal and adds up their weights: each
group keeps its first row's values, taken from the Arrow table itself, so no
value round-trips through DuckDB's types.
"""

from __future__ import annotations

import functools
import threading
import weakref
from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING, Any

import pyarrow as pa
import pyarrow.compute as pc

from sverify import _duckdb
from sverify._keys import canonical_key
from sverify._scan import Native

if TYPE_CHECKING:
    import duckdb

WEIGHT = "__weight"
_ROW = "__sverify_row"

_DB: duckdb.DuckDBPyConnection | None = None
_LOCK = threading.Lock()


def _forget_cursor() -> None:
    global _DB
    _DB = None


_duckdb.on_reset(_forget_cursor)


def _q(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


def _sql(sql: str, **tables: pa.Table | Native) -> pa.Table:
    """Run `sql` over `tables` (Arrow tables, or tables DuckDB reads where
    they are) on the process's DuckDB database (`sverify._duckdb`)."""
    global _DB
    with _LOCK:
        if _DB is None:
            _DB = _duckdb.cursor()
        db = _DB
        drops: list[Callable[[], None]] = []
        try:
            for name, table in tables.items():
                if isinstance(table, Native):
                    drops.append(table.attach(db, name))
                else:
                    db.register(name, table)
                    drops.append(functools.partial(_unregister, db, name))
            return db.sql(sql).to_arrow_table()
        finally:
            for drop in drops:
                drop()


def _unregister(db: duckdb.DuckDBPyConnection, name: str) -> None:
    db.unregister(name)


def _call(name: str, *args: object) -> Any:
    # `pyarrow.compute`'s functions are generated at import, so type
    # checkers do not see them; `call_function` is typed.
    return pc.call_function(name, list(args))


def _is_in(values: Any, value_set: Any) -> Any:
    """Whether each of `values` is in `value_set`."""
    return pc.call_function("is_in", [values], pc.SetLookupOptions(value_set=value_set))


def _indices(n: int) -> pa.Array:
    ones = pa.repeat(pa.scalar(1, pa.int64()), n)
    return _call("subtract", _call("cumulative_sum", ones), 1)


def weighted(rows: pa.Table, weight: int) -> pa.Table:
    """`rows` with the weight `weight` on every row."""
    return rows.append_column(WEIGHT, pa.repeat(pa.scalar(weight, pa.int64()), rows.num_rows))


def rows_of(z: pa.Table) -> pa.Table:
    """The rows of a weighted table, without the weights."""
    return z.drop_columns([WEIGHT])


def negated(z: pa.Table) -> pa.Table:
    return z.set_column(z.num_columns - 1, WEIGHT, _call("negate", z.column(WEIGHT)))


def concat(parts: Sequence[pa.Table]) -> pa.Table:
    """The tables one after the other, in the first one's schema (types and
    nullability may differ in name only, as `string` and `large_string`)."""
    schema = parts[0].schema
    return pa.concat_tables([p.cast(schema) if p.schema != schema else p for p in parts])


def grouped(z: pa.Table, sums: Sequence[str] = (WEIGHT,), *, nonzero: str = WEIGHT) -> pa.Table:
    """The rows of `z`, one per group of equal rows (all columns but `sums`),
    with each of the `sums` columns added up over the group; groups whose
    `nonzero` sum is 0 are left out. Each group keeps its first row's values,
    and the groups are in the order of their first rows."""
    if z.num_rows == 0:
        return z
    keys = [c for c in z.column_names if c not in sums]
    indexed = pa.Table.from_arrays(
        [*(z.column(c) for c in keys), _indices(z.num_rows), *(z.column(c) for c in sums)],
        names=[*keys, _ROW, *sums],
    )
    totals = ", ".join(f"CAST(sum({_q(c)}) AS BIGINT) AS {_q(c)}" for c in sums)
    group = f"GROUP BY {', '.join(map(_q, keys))}" if keys else ""
    out = _sql(
        f"SELECT min({_q(_ROW)}) AS {_q(_ROW)}, {totals} FROM z {group} "
        f"HAVING sum({_q(nonzero)}) <> 0 ORDER BY 1",
        z=indexed,
    )
    first = out.column(_ROW)
    columns = [z.column(c).take(first) for c in keys]
    columns += [out.column(c).cast(z.schema.field(c).type) for c in sums]
    schema = pa.schema([z.schema.field(c) for c in [*keys, *sums]])
    return pa.Table.from_arrays(columns, schema=schema)


def consolidated(*parts: pa.Table) -> pa.Table:
    """The weighted tables added up: the weights of equal rows summed, rows
    of weight 0 left out."""
    return grouped(concat(parts))


def positive(z: pa.Table) -> pa.Table:
    """The rows of positive weight."""
    return z.filter(_call("greater", z.column(WEIGHT), 0))


def negative(z: pa.Table) -> pa.Table:
    """The rows of negative weight."""
    return z.filter(_call("less", z.column(WEIGHT), 0))


def split(z: pa.Table) -> tuple[pa.Table, pa.Table]:
    """The bags of rows a weighted table inserts and deletes."""
    return expanded(positive(z)), expanded(positive(negated(z)))


class ChangeLog[T]:
    """A table's changes by version, the last `keep` of them (all if None).
    It holds every change after version `floor`.

    A source's readers report the version each has durably committed
    (`consumed`): written to its sink, or refreshed where it has none,
    and the log drops the changes every reader has read: a source then keeps
    the changes no reader has, not every change since it was built (#1329).
    A reader older than the log, one it no longer counts, gets the whole
    table to diff (`since` is None), so dropping a change costs time, never
    a result."""

    def __init__(self, keep: int | None = None, floor: int = 0) -> None:
        self.keep = keep
        self.floor = floor
        self.entries: list[tuple[int, T]] = []
        self.readers: weakref.WeakKeyDictionary[object, int] = weakref.WeakKeyDictionary()
        """Each reader's committed version; a reader that is gone counts no more."""

    def consumed(self, reader: object, version: int) -> None:
        """`reader` has durably committed `version`: drop the changes every
        reader has read. The change at the oldest reader's version stays: a
        sink reads its cursor there (`at`) once that reader commits."""
        self.readers[reader] = version
        oldest = min(self.readers.values())
        if oldest > self.floor:
            self.entries = [(v, c) for v, c in self.entries if v >= oldest]
            self.floor = oldest

    def add(self, version: int, change: T) -> None:
        self.entries.append((version, change))
        if self.keep is not None and len(self.entries) > self.keep:
            self.floor = self.entries.pop(0)[0]

    def reset(self, version: int) -> None:
        """Forget every change: the log holds those after `version`."""
        self.entries, self.floor = [], version

    def since(self, version: int) -> list[T] | None:
        """The changes after `version`, or None if they are not all held."""
        if version < self.floor:
            return None
        return [c for v, c in self.entries if v > version]

    def at(self, version: int) -> T | None:
        return next((c for v, c in self.entries if v == version), None)


def has_negative(z: pa.Table) -> bool:
    return _call("any", _call("less", z.column(WEIGHT), 0)).as_py() is True


def expanded(z: pa.Table) -> pa.Table:
    """The bag of rows of a weighted table without negative weights: each row
    as many times as its weight."""
    w = z.column(WEIGHT)
    rows = rows_of(z)
    if z.num_rows == 0 or _call("all", _call("equal", w, 1)).as_py():
        return rows
    if has_negative(z):
        raise ValueError("a bag of rows cannot hold a negative number of copies")
    idx = pa.table({_ROW: _indices(z.num_rows), WEIGHT: w})
    take = _sql(f"SELECT {_q(_ROW)} FROM idx, range({_q(WEIGHT)}) ORDER BY 1", idx=idx)
    return rows.take(take.column(_ROW))


def total(z: pa.Table) -> int:
    """How many rows `z` adds (positive weights) or removes (negative)."""
    s = _call("sum", z.column(WEIGHT)).as_py()
    return 0 if s is None else s


def inserted_count(z: pa.Table) -> int:
    return total(positive(z))


def deleted_count(z: pa.Table) -> int:
    return -total(negative(z))


def row_count(table: pa.Table | Native) -> int:
    """How many rows `table` has."""
    if isinstance(table, pa.Table):
        return table.num_rows
    return int(_sql("SELECT count(*) AS n FROM t", t=table).column(0)[0].as_py())


def duplicate_keys(
    table: pa.Table | Native, cols: Sequence[str], among: pa.Table | None = None
) -> int:
    """How many copies beyond the first the keys `cols` of `table` have:
    over all keys, or only over the keys of `among` (a table with the
    columns `cols`). Keys are equal as rows are (NULLs equal)."""
    key = ", ".join(map(_q, cols))
    dup = f"SELECT {key}, count(*) AS n FROM t GROUP BY {key} HAVING count(*) > 1"
    t = table if isinstance(table, Native) else table.select(cols)
    if among is None:
        out = _sql(f"SELECT coalesce(sum(n - 1), 0) AS d FROM ({dup})", t=t)
    else:
        same = " AND ".join(f"d.{_q(c)} IS NOT DISTINCT FROM a.{_q(c)}" for c in cols)
        out = _sql(
            f"SELECT count(*) AS d FROM ({dup}) d WHERE EXISTS (SELECT 1 FROM a WHERE {same})",
            t=t,
            a=among.select(cols),
        )
    return out.column("d")[0].as_py()


def duplicate_key_rows(
    table: pa.Table | Native, cols: Sequence[str], among: pa.Table | None, limit: int
) -> pa.Table:
    """Up to `limit` rows whose key `cols` occurs more than once in
    `table`: rows of `table`, or with `among`, rows of `among` (inserted
    rows). Keys are equal as rows are (NULLs equal)."""
    key = ", ".join(map(_q, cols))
    dup = f"SELECT {key} FROM t GROUP BY {key} HAVING count(*) > 1"
    same = " AND ".join(f"d.{_q(c)} IS NOT DISTINCT FROM r.{_q(c)}" for c in cols)
    rows = "t" if among is None else "a"
    query = (
        f"SELECT r.* FROM {rows} r WHERE EXISTS (SELECT 1 FROM ({dup}) d WHERE {same}) "
        f"LIMIT {limit}"
    )
    if among is None:
        return _sql(query, t=table)
    return _sql(query, t=table, a=among)


_ONE = "__sverify_one"


def missing(table: pa.Table | Native, change: pa.Table) -> pa.Table:
    """The rows the weighted table `change` deletes more copies of than
    `table` holds, each with the number of copies it lacks as its weight.
    DuckDB counts the copies, so a `Scan` is read from its files."""
    deletes = grouped(negative(change))
    if deletes.num_rows == 0:
        return deletes
    keys = rows_of(deletes).column_names
    indexed = deletes.append_column(_ROW, _indices(deletes.num_rows))
    same = " AND ".join(f"t.{_q(c)} IS NOT DISTINCT FROM d.{_q(c)}" for c in keys)
    w, row, one = _q(WEIGHT), _q(_ROW), _q(_ONE)
    out = _sql(
        f"SELECT d.{row} AS {row}, -d.{w} - count(t.{one}) AS {w} FROM d "
        f"LEFT JOIN (SELECT 1 AS {one}, * FROM t) t ON {same} "
        f"GROUP BY d.{row}, d.{w} HAVING count(t.{one}) < -d.{w} ORDER BY 1",
        d=indexed,
        t=table,
    )
    rows = rows_of(deletes).take(out.column(_ROW))
    return rows.append_column(WEIGHT, out.column(WEIGHT).cast(pa.int64()))


def _same_rows(keys: Sequence[str], a: str, b: str) -> str:
    """SQL: rows `a` and `b` are equal as the model compares them, for
    tables with canonical doubles (NULLs equal, one NaN, one zero; lists and
    structs by their elements)."""
    if not keys:
        return "TRUE"
    return " AND ".join(f"{a}.{_q(c)} IS NOT DISTINCT FROM {b}.{_q(c)}" for c in keys)


def matching(z: pa.Table | Native, rows: pa.Table) -> pa.Table:
    """The rows of the weighted table `z` equal to some row of `rows` (a
    table with `z`'s row columns, and maybe a weight), with their weights."""
    keys = [c for c in z.schema.names if c != WEIGHT]
    same = _same_rows(keys, "z", "r")
    out = _sql(f"SELECT * FROM z WHERE EXISTS (SELECT 1 FROM r WHERE {same})", z=z, r=rows)
    return out.cast(z.schema)


def split_matching(table: pa.Table, rows: pa.Table) -> tuple[pa.Table, pa.Table]:
    """The rows of `table` (a plain table) equal to some row of `rows` (a
    table with its columns, and maybe a weight), and the other rows."""
    keys = table.column_names
    n = table.num_rows
    if not n or not rows.num_rows:
        return table.slice(0, 0), table
    indexed = table.append_column(_ROW, _indices(n))
    same = _same_rows(keys, "t", "r")
    hit = _sql(
        f"SELECT {_q(_ROW)} FROM t WHERE EXISTS (SELECT 1 FROM r WHERE {same})", t=indexed, r=rows
    )
    rows_hit = hit.column(_ROW)
    mask = _is_in(_indices(n), rows_hit)
    return table.take(rows_hit), table.filter(_call("invert", mask))


def weights_in(z: pa.Table | Native, rows: pa.Table) -> pa.Array:
    """The weight in the weighted table `z` of each row of `rows` (a table
    with `z`'s row columns, and maybe a weight), 0 where `z` lacks it."""
    if rows.num_rows == 0:
        return pa.array([], pa.int64())
    keys = [c for c in z.schema.names if c != WEIGHT]
    indexed = pa.Table.from_arrays(
        [*(rows.column(c) for c in keys), _indices(rows.num_rows)], names=[*keys, _ROW]
    )
    same = _same_rows(keys, "z", "r")
    out = _sql(
        f"SELECT r.{_q(_ROW)}, coalesce(sum(z.{_q(WEIGHT)}), 0) AS w FROM r "
        f"LEFT JOIN z ON {same} GROUP BY r.{_q(_ROW)} ORDER BY 1",
        z=z,
        r=indexed,
    )
    return out.column("w").combine_chunks().cast(pa.int64())


# Retention over Arrow state (`sverify._retention` uses them).


def _scalar(value: Any, dtype: pa.DataType) -> pa.Scalar:
    return pa.scalar(value, type=dtype)


def after(table: pa.Table, column: str, cutoff: Any) -> pa.Table:
    """The rows of `table` whose bucket `column` starts after `cutoff`."""
    col = table.column(column)
    return table.filter(_call("greater", col, _scalar(cutoff, col.type)))


def through(table: pa.Table, column: str, cutoff: Any) -> pa.Table:
    """The rows of `table` whose bucket starts at or before `cutoff`."""
    col = table.column(column)
    return table.filter(_call("less_equal", col, _scalar(cutoff, col.type)))


def buckets(table: pa.Table, column: str) -> int:
    """How many distinct buckets `table` has."""
    return _call("count_distinct", table.column(column)).as_py() if table.num_rows else 0


def instants_schema(schema: pa.Schema) -> pa.Schema:
    """`schema` with each timestamp that has a time zone labelled UTC (#1725): an
    engine labels an instant with its session's or the host's zone (DuckDB gives
    `tz=Europe/Berlin` under that `TimeZone`), and the instant is the same."""
    return pa.schema(
        [
            pa.field(f.name, pa.timestamp(f.type.unit, tz="UTC"), f.nullable, f.metadata)
            if pa.types.is_timestamp(f.type) and f.type.tz not in (None, "UTC")
            else f
            for f in schema
        ],
        metadata=schema.metadata,
    )


def instants_in_utc(table: pa.Table) -> pa.Table:
    """`table` with its instants labelled UTC (`instants_schema`): a native
    relabelling of the type, no loop over the values."""
    schema = instants_schema(table.schema)
    return table if schema.equals(table.schema) else table.cast(schema)


def arrow_of(z: pa.Table | Native) -> pa.Table:
    return instants_in_utc(z.to_arrow() if isinstance(z, Native) else z)


def by_keys(
    state: pa.Table, columns: Sequence[str], keys: pa.Table, *, keep: bool = True
) -> pa.Table:
    """The rows of `state` whose `columns` equal a row of `keys` (the same
    number of columns, in order), NULLs equal; with `keep=False`, the other
    rows."""
    if not keys.num_rows or not state.num_rows:
        return state.slice(0, 0) if keep else state
    # Each key column as dictionary indices over both tables, NULL its own
    # value, so a hash join matches NULLs. A key is an identity boundary (D31):
    # one zero and one NaN, on copies, the stored values stay raw. Encoded
    # after the chunks are combined, since pyarrow cannot unify per-chunk
    # dictionaries that hold NULL.
    left, right = {}, {}
    n = state.num_rows
    for i, c in enumerate(columns):
        t = state.schema.field(c).type
        both = pa.chunked_array([*state.column(c).chunks, *keys.column(i).cast(t).chunks], type=t)
        both = canonical_key(both.combine_chunks())
        codes = both.dictionary_encode(null_encoding="encode").indices
        left[f"__k{i}"], right[f"__k{i}"] = codes[:n], codes[n:]
    marked = state.append_column("__row", _indices(n))
    for k, v in left.items():
        marked = marked.append_column(k, v)
    hits = marked.join(pa.table(right), list(right), join_type="left semi" if keep else "left anti")
    return state.take(hits.column("__row"))
