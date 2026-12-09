"""A bare `.sql` file as a `check` target (#1362): one query, the schemas of
the tables it reads from a file, and the verdict `verify` gives with no
contract (it reports what the query computes and what it can raise)."""

from __future__ import annotations

import inspect
import json
import re
from pathlib import Path
from typing import Any

import ibis

from sverify.cli._common import UsageError
from sverify.cli._discover import Checked, Discovery
from sverify.errors import UnsupportedError


def read_schemas(path: Path, dialect: str) -> dict[str, ibis.Schema]:
    """`{table: {column: type}}` from a YAML or JSON file, each type a name of
    `dialect`'s (`"BIGINT"`, `"VARCHAR NOT NULL"`), read by its front-end's type
    mapper (`SQLFrontEnd.types`): `INT8` is DuckDB's BIGINT (#3128)."""
    if not path.is_file():
        raise UsageError(f"{path}: no such schema file")
    text = path.read_text(encoding="utf-8")
    try:
        if path.suffix == ".json":
            raw = json.loads(text)
        else:
            try:
                import yaml
            except ImportError:
                raise UsageError(
                    f"{path}: reading YAML needs pyyaml (pip install 'sverify[odcs]'); "
                    "a .json schema file needs nothing"
                ) from None
            raw = yaml.safe_load(text)
    except (ValueError, OSError) as e:
        raise UsageError(f"{path}: cannot read the schemas: {e}") from e
    ok = isinstance(raw, dict) and all(
        isinstance(cols, dict) and all(isinstance(t, str) for t in cols.values())
        for cols in raw.values()
    )
    if not ok:
        raise UsageError(f"{path}: the schemas are `{{table: {{column: type}}}}`, types as strings")
    return {str(t): _schema(path, cols, dialect) for t, cols in raw.items()}


def _schema(path: Path, cols: dict[Any, str], dialect: str) -> ibis.Schema:
    """One table's columns, their types read as `dialect` names them."""
    from sverify.contracts import input_schema
    from sverify.profiles import sql_front_end

    types = sql_front_end(dialect)[1].types
    if types is None:  # a front-end that brings no mapper
        return input_schema({str(c): t for c, t in cols.items()})
    out = {}
    for c, t in cols.items():
        m = re.fullmatch(r"(.*?)\s+NOT\s+NULL", t.strip(), re.IGNORECASE)
        try:
            dtype = types.from_string(m[1] if m else t.strip(), nullable=not m)
        except Exception:  # noqa: BLE001 - SQLGlot and Ibis raise several kinds
            dtype = None
        if dtype is None or dtype.is_unknown():
            raise UsageError(f"{path}: column {c!r} has type {t!r}, which {dialect} does not name")
        out[str(c)] = dtype
    return ibis.schema(out)


def read_query(path: Path, dialect: str) -> str:
    """The one statement of the file."""
    import sqlglot

    text = path.read_text(encoding="utf-8")
    try:
        statements = [s for s in sqlglot.parse(text, read=dialect) if s is not None]
    except ValueError as e:  # an unknown dialect name
        raise UsageError(f"dialect {dialect!r}: {e}") from None
    except sqlglot.errors.SqlglotError as e:
        raise UsageError(f"{path}: cannot parse the SQL: {str(e).splitlines()[0]}") from e
    if len(statements) != 1:
        raise UsageError(f"{path}: one query per file, found {len(statements)} statements")
    return text


def load_sql(
    path: Path,
    out: Discovery,
    schema: str | None,
    dialect: str | None,
    semantics: str | None,
) -> Discovery:
    """Prove the query of `path` over the schemas of `schema`, into `out`.
    `dialect` and `semantics` are `sverify.sql`'s, with its defaults."""
    import sverify as sv

    # `sverify.sql`'s own defaults, and its own check of both names.
    defaults = inspect.signature(sv.sql).parameters
    dialect = dialect or defaults["dialect"].default
    semantics = semantics or defaults["semantics"].default
    if schema is None:
        raise UsageError(f"{path}: a .sql file needs --schema FILE, the types of its tables")
    query = read_query(path, dialect)
    try:
        step: Any = sv.sql(query, dialect=dialect, semantics=semantics)  # type: ignore[arg-type]
    except UnsupportedError:
        raise
    except ValueError as e:  # an unknown dialect or semantics
        raise UsageError(str(e)) from None
    schemas = read_schemas(Path(schema), dialect)
    missing = [t for t in step.tables if t not in schemas]
    if missing:
        raise UsageError(f"{Path(schema)} has no schema for: {', '.join(missing)}")
    # `verify` reads a SQL string as the default dialect's, DuckDB's, and writes
    # its findings in SQL; another dialect's query is verified as its own
    # `sverify.sql` over the tables (#3129).
    target: Any = query
    if dialect != defaults["dialect"].default:
        tables = {t: ibis.table(schemas[t], name=t) for t in step.tables}
        target = sv.sql(query, dialect=dialect, semantics=semantics, **tables)  # type: ignore[arg-type]
    report = sv.verify(
        target,
        tables=schemas,
        counterexamples=0,
        semantics=semantics,  # type: ignore[arg-type]
    )
    out.checked.append(Checked(path.stem, [], report, [], {}, step))
    return out
