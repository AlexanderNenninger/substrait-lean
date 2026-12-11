"""The state store: the contract an engine meets to run incremental pipelines
(#1189).

Internal: not part of sverify's public API. An engine's plugin names its
runtime (`ProfilePlugin.runtime`, a `sverify.profiles.Runtime`), whose
instances are its stores; `store_for` makes one. sverify holds no state
of its own and picks no store. `sverify._state` adds up states (`Merger`).
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING, Any

import pyarrow as pa

from sverify._keys import canonical_key
from sverify._scan import Native
from sverify._weighted import _indices

if TYPE_CHECKING:
    from sverify.profiles import Runtime

type State = Any
"""A weighted table as the engine holds it: its store's handle (`Runtime`'s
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


def store_for(engine: object) -> Runtime[Any]:
    """The store of the engine a view's plans run on: an instance of its
    plugin's `Runtime`.

    Raises:
        ValueError: The engine's plugin has no runtime, so it keeps no
            pipeline state.
    """
    from sverify import profiles

    plugin = profiles.find(engine)
    name = plugin.engine if plugin is not None else engine
    if plugin is None or plugin.runtime is None:
        runtimes = sorted(p.engine for p in profiles.plugins().values() if p.runtime is not None)
        raise ValueError(
            f"{name!r} has no runtime (its plugin has no ProfilePlugin.runtime), "
            "so it refreshes no node: refresh on an engine with one"
            + (f" ({', '.join(map(repr, runtimes))})" if runtimes else "")
        )
    return plugin.runtime()
