"""The state store: the contract an engine meets to run incremental pipelines
(#1189).

Internal: not part of sverify's public API. An engine's plugin names its
store (`ProfilePlugin.store`); `store_for` finds it. sverify holds no state
of its own and picks no store. `sverify._state` adds up states (`Merger`).
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from typing import Any

import pyarrow as pa

from sverify._keys import canonical_key
from sverify._scan import Native, Scan
from sverify._weighted import (
    WEIGHT,
    _indices,
    after,
    buckets,
    expanded,
    has_negative,
    negated,
    through,
    weighted,
)

type State = Any
"""A weighted table as the engine holds it: its store's handle (`Store`'s
`S`), opaque to sverify, which passes it between the engine's store and its
runner."""


MERGE_A, MERGE_B = "$merge_a", "$merge_b"
"""The names of the two tables the merge plan reads (`sverify._state.Merger`)."""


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


class Store[S](ABC):
    """Where a view keeps its state: the contract an engine's plugin meets to
    run incremental pipelines (`ProfilePlugin.store`, #1189). An engine that
    runs only one-shot plans has none.

    `S` is the engine's own handle on a weighted table (`Resident` for a
    table DuckDB holds, `sverify._parts.PartsState` for Polars and Spark),
    opaque to sverify. The invariant: state stays a handle. The operations
    take and give back handles, so the state stays
    where the engine keeps it; only answers cross into concrete data (a
    count, whether a weight is negative, how many buckets were retired, a
    bounded set of violating keys), and the rows a sink writes at the end.

    `keep`: whether merges leave their result where the engine holds it."""

    keep = False

    def reads(self, scan: Scan, engine: object) -> bool:
        """Whether `engine` (a name, or a session the plugin recognises) reads
        `scan`, a table format's version as its files, itself, so that a
        pipeline holds such a source as those files and keeps no copy of it
        (#2907). Default: no."""
        return False

    @abstractmethod
    def merge(self, plan: str, schema: pa.Schema, a: S, b: S, *, keep: bool) -> S | pa.Table:
        """The weighted tables `a` and `b` added up by the merge `plan`
        (`sverify._state.Merger`: its tables are `MERGE_A` and `MERGE_B`), run
        on the store's engine: the result as the store's state with `keep`,
        else an Arrow table. Raises `Unsupported` where the engine refuses
        the plan."""

    def kept(self, table: pa.Table) -> S:
        """A weighted Arrow table as the store's state: the table itself, for
        a store that holds Arrow tables."""
        return table  # type: ignore[return-value]

    def copy(self, z: S) -> S:
        """A state with the rows of `z` that a later `apply` leaves alone:
        `z` itself, for a store whose states are never changed in place."""
        return z

    def apply(self, updates: list[tuple[S, pa.Table, pa.Table]]) -> None:
        """For each `(state, change, merged)`, all or none: replace the rows
        of `state` equal to a row of `change` by `merged`, in place. Only a
        store whose states are changed in place (`keep`) has it."""
        raise NotImplementedError(f"{type(self).__name__} changes no state in place")

    # The operations below do what an Arrow table needs (a change, the state
    # per group): `sverify._weighted`, in the Python process. A store
    # overrides them for the handles of its own engine and calls them for an
    # Arrow table.

    def weighted(self, rows: S, weight: int = 1) -> S:
        """`rows` (a batch the engine read) with the weight `weight` on
        every row."""
        return weighted(arrow_of(rows), weight)  # type: ignore[arg-type, return-value]

    def negated(self, z: S) -> S:
        """`z` with every weight negated."""
        return negated(arrow_of(z))  # type: ignore[arg-type, return-value]

    def expanded(self, z: S) -> S:
        """Each row as many times as its weight."""
        return expanded(arrow_of(z))  # type: ignore[arg-type, return-value]

    def prune(self, rows: pa.Table, keep: frozenset[str]) -> pa.Table:
        """`rows` as the store holds a table that keeps only the columns `keep`
        (#1329, reduction 2): here, the others NULL, which Parquet stores at
        almost no cost. `WEIGHT` stays."""
        return pa.table(
            [
                c if f.name in keep or f.name == WEIGHT else pa.nulls(len(rows), f.type)
                for f, c in zip(rows.schema, rows.columns, strict=True)
            ],
            schema=rows.schema,
        )

    def widen(self, rows: S, schema: pa.Schema) -> S:
        """`rows` (an expanded state of pruned rows, `prune`) with every column
        of `schema`, a column `prune` dropped as NULL: here, `rows` as they are."""
        return rows

    def has_negative(self, z: S) -> bool:
        """Does a row of `z` have a negative weight?"""
        return has_negative(arrow_of(z))  # type: ignore[arg-type]

    def retire(self, view, column: str, cutoff: object) -> int:
        """Drop the rows of `view.state` whose bucket `column` starts at or
        before `cutoff` (`sverify._retention`); returns how many buckets."""
        state = arrow_of(view.state)
        gone = buckets(through(state, column, cutoff), column)
        view.state = after(state, column, cutoff)
        return gone

    def with_keys(self, z: S, columns: Sequence[str], keys: S) -> S:
        """The rows of `z` whose `columns` equal a row of `keys` (the same
        number of columns, in order), NULLs equal."""
        return by_keys(arrow_of(z), columns, arrow_of(keys))  # type: ignore[arg-type, return-value]

    def without_keys(self, z: S, columns: Sequence[str], keys: S) -> S:
        """The rows of `z` whose `columns` equal no row of `keys`: the rows
        `with_keys` leaves out."""
        return by_keys(arrow_of(z), columns, arrow_of(keys), keep=False)  # type: ignore[arg-type, return-value]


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


def store_for(engine: object) -> Store[Any]:
    """The store of the engine a view's plans run on (`ProfilePlugin.store`).

    Raises:
        ValueError: The engine's plugin has no store: it runs one-shot plans
            only, no incremental pipeline.
    """
    from sverify import profiles

    plugin = profiles.find(engine)
    name = plugin.engine if plugin is not None else engine
    if plugin is None or plugin.store is None:
        stores = sorted(p.engine for p in profiles.plugins().values() if p.store is not None)
        raise ValueError(
            f"{name!r} keeps no pipeline state (its plugin has no ProfilePlugin.store), "
            "so it refreshes no node: refresh on an engine with a store"
            + (f" ({', '.join(map(repr, stores))})" if stores else "")
            + f", or run the node's plan once with sverify.engines.run(con, plan, {name!r})"
        )
    return plugin.store()
