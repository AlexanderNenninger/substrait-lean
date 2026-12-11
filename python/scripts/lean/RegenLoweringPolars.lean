import Sverify.Engines.LoweringSearch
import Sverify.Polars.LoweringSchemas

/-!
# Regenerating the Polars lowering (`poe regen-lowering`)

Runs the lowering generator's search (`engines/Sverify/Engines/LoweringSearch.lean`)
for Polars's profile and writes what it finds, entries and proofs, to
`engines/polars/Sverify/Polars/LoweringOn`. A build checks those modules and
never searches; run this when `Profile.polars`, the generator or the model's
functions change. Not part of the library: `lake build` does not elaborate it.
-/

namespace Substrait

attribute [local instance] Boxes.Ambient.none in
generate_lowering polarsOn : Profile.polars
  unfolding [Profile.polars, UnFn.polarsTmpl, BinFn.polarsTmpl]
  using []
  -- Polars has no shift (polars-int-shift): `&`, `|`, `^` are schemas of the native call. Its
  -- `*` of decimals rounds (polars-decimal-arith): `dmul` is a hand-built entry. Its `round(x, d)`
  -- is a partial hand-built entry (`Polars.froundToEntry`). Its `str.find` counts characters
  -- from 0 (polars-strpos-2): `strpos` is a hand-built entry; its split is a schema that keeps an empty
  -- pattern unreached (rulings 286, 290). Its `str.slice` counts code points from 0:
  -- `substring` is a partial hand-built entry over it (`Polars.substrEntry`, ruling 286 B).
  excluding [BinFn.bit, BinFn.dmul, UnFn.froundTo, BinFn.strpos, BinFn.splitFirst, BinFn.substr]
  hand_written LoweringSearch.polarsSchemas
  writing "engines/polars/Sverify/Polars/LoweringOn"
  refusing [BinFn.fmod, UnFn.ftod]
  identity Profile.polars_un_same Profile.polars_bin_same

end Substrait
