import Sverify.Engines.LoweringSearch
import Sverify.DuckDB.LoweringCache
import Sverify.DuckDB.LoweringLemmas
import Sverify.DuckDB.LoweringSchemas
import Sverify.DuckDB.Boxes

/-!
# Regenerating the DuckDB lowering (`poe regen-lowering`)

Runs the lowering generator's search (`engines/Sverify/Engines/LoweringSearch.lean`)
for DuckDB's profile under its default settings, and writes what it finds,
entries and proofs, to `engines/duckdb/Sverify/DuckDB/LoweringOn`. A build checks those
modules and never searches; run this when `Profile.duckdb`, the generator or
the model's functions change (a build that fails in those modules, or
`tests/lowering/duckdb.expected`, says so). Not part of the library: `lake
build` does not elaborate it.
-/

namespace Substrait

-- DuckDB's black boxes (#1189).
open scoped Substrait.DuckDB

generate_lowering duckdbOn : Profile.duckdb { errorOnDivZero := true }
  unfolding [Profile.duckdb, BinFn.onFloats, duckBin, duckUn, duckZero, duckShl, nanCase, isInfCode,
    FMath.inDomain, FMath.lo?, FMath.hi?, FMath.apply, domainIssue, nanIssue, negInfPow,
    duckNegInfPow, atan2?, logb?]
  using [Lowering.ref_fit, Lowering.apply_fit_int, Lowering.apply_fit_null, Lowering.apply_fit_bool,
    Lowering.apply_fit_str, Lowering.apply_fit_list, Lowering.apply_fit_struct,
    Lowering.apply_fit_float, Lowering.apply_fit_date, Lowering.apply_fit_ts, Lowering.apply_fit_tod,
    Lowering.apply_fit_dec, IntWidth.fit, IntWidth.lo, IntWidth.hi,
    IntWidth.half, IntWidth.modulus, Lowering.tmod_add_tmod, Profile.duckdb_imod_pos,
    Lowering.duck_imod_pos, Lowering.duck_dadd, Lowering.duck_dsub,
    Lowering.shl_apply, Lowering.shr_apply, Int.reduceToNat, Nat.reducePow,
    Lowering.apply_ffloor_int, Lowering.apply_ffloor_null, Lowering.apply_ffloor_bool,
    Lowering.apply_ffloor_str, Lowering.apply_ffloor_list, Lowering.apply_ffloor_float,
    Lowering.apply_ffloor_date, Lowering.apply_ffloor_ts, Lowering.apply_ffloor_tod,
    Lowering.apply_ffloor_dec, Lowering.apply_ffloor_struct, Lowering.pow2Chain_eval, List.mem_range,
    Lowering.duck_bin_nondouble_l, Lowering.duck_bin_nondouble_r, Lowering.duck_un_nondouble,
    Lowering.ref_bin_nondouble_l, Lowering.ref_bin_nondouble_r,
    BinFn.apply_eq_nondouble_l, BinFn.apply_eq_nondouble_r, BinFn.apply_lt_nondouble_l,
    BinFn.apply_lt_nondouble_r, Value.isNum_float_nondouble]
  -- `sverify_split_first`'s entry is a schema (ruling 286, 290): no other template calls it.
  -- A decimal cast to an integer rounds half away from zero on DuckDB (duckdb-R9): a
  -- hand-built entry, `Lowering.dtruncEntry`, and no other template calls it (ruling 290).
  -- `round(x, d)` is a family over `d`: the hand-built `Lowering.froundToEntry`, DuckDB's
  -- own call (D75).
  excluding [UnFn.fit, UnFn.dtextFull, UnFn.dtrunc, UnFn.froundTo, BinFn.splitFirst]
  hand_written LoweringSearch.duckdbSchemas
  cache loweringCache
  writing "engines/duckdb/Sverify/DuckDB/LoweringOn"
  proving_guards
  identity Profile.duckdb_un_same Profile.duckdb_bin_same

end Substrait
