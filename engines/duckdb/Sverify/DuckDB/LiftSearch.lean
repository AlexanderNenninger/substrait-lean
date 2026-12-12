import Lean
import Sverify.Frontend.Parse
import Sverify.Frontend.SubstraitJson
import Sverify.DuckDB.LiftProof
import Sverify.Engines.LiftSearch

/-!
# The lift generator (#268)

`generate_lift L : s using [lemmas]` builds, at build time, the table of what
DuckDB's SQL functions (`DuckFn`, `engines/duckdb/Sverify/DuckDB/SQL.lean`) lift to under
the semantics `s`: for each, a Substrait expression over its arguments that
the parser (`Parse.parseExpr`) reads as the same function. It is the lowering
search (`engines/Sverify/Engines/LoweringSearch.lean`) run backwards.

For each `DuckFn` it builds templates around a **core**:

* a Substrait call: a function of the right arity (`divide`, `sverify_fmod`,
  `log10`, `greatest_skip_null`, …) on the arguments as they are or cast to the
  result's type (Substrait's signatures take and give one type), with every
  assignment of the options the parser accepts (`Parse.optionAccepts`);
* the cast of the argument to the result's type;
* a constant of the result's type.

A core may sit under a chain of up to four **guards**, `CASE WHEN g THEN v
ELSE … END`, where `g` tests arguments (`IS [NOT] NULL`, `isnan`, `= 0`,
`< 0`, `0 <`, infinite, or two such tests of different arguments joined by
`AND`) and `v` is a constant (`NULL`, NaN, `±∞`, `-1`, `0`, `1`) or an
argument. The chain is built greedily on the sample rows: a guard fires only
where its value is right, and the chain catches every row the core gets
wrong. This states what Substrait's options cannot: DuckDB's `log(0)` is
`-∞`. Templates with fewer guards are tried first.

An aggregate (`DuckAgg`) lifts to measures and an expression that finishes
them: one measure (`avg` or `sum`), or the exact `sum` and the `count` divided
as doubles; each is read by `Parse.parseMeasure`, compared with
`DuckAgg.eval` on sample groups, and proved for every group.

Each candidate is read by the parser, evaluated on sample arguments under the
reference, and compared with `DuckFn.eval`; the first that agrees on all of
them is proved for every argument of the function's types. The entry is a
definition with that proof, so the kernel checks it.

Trusted: that the parser's output for the entry's JSON is the template the
proof is about. The parser is `partial`, so the kernel cannot run it; the
generator runs it (compiled, as `substrait-check` does) and records the result.

A function without an entry fails the build, and `L.coverage` lists it.

The search and the writer are the surface's
(`engines/Sverify/Engines/LiftSearch.lean`, `LiftGen`); this module is DuckDB's
`generate_lift`. DuckDB's surface (`duckSurface`), the entries' types and the
proofs' tactics and simp sets are in `engines/duckdb/Sverify/DuckDB/LiftProof.lean`,
which the generated entries import.
-/

namespace Substrait

-- The generator searches DuckDB's lift: DuckDB's black boxes (#1189).
open scoped Substrait.DuckDB

namespace LiftSearch

open Lean Meta Elab Command Term

/-- Read a candidate as the parser does. -/
def parse (f : DuckFn) (j : Json) : Option Substrait.Expr := duckSurface.parse f j

deriving instance Lean.ToExpr for DuckType
deriving instance Lean.ToExpr for DuckAgg
deriving instance Lean.ToExpr for Semantics

unsafe def evalSemanticsImpl (e : Lean.Expr) : TermElabM Semantics :=
  Meta.evalExpr Semantics (Lean.mkConst ``Semantics) e
@[implemented_by evalSemanticsImpl] opaque evalSemantics (e : Lean.Expr) : TermElabM Semantics

unsafe def evalDuckAggImpl (e : Lean.Expr) : TermElabM DuckAgg := Meta.evalExpr DuckAgg (Lean.mkConst ``DuckAgg) e
@[implemented_by evalDuckAggImpl] opaque evalDuckAgg (e : Lean.Expr) : TermElabM DuckAgg

unsafe def evalDuckFnImpl (e : Lean.Expr) : TermElabM DuckFn := Meta.evalExpr DuckFn (Lean.mkConst ``DuckFn) e
@[implemented_by evalDuckFnImpl] opaque evalDuckFn (e : Lean.Expr) : TermElabM DuckFn

/-- The generated module a function's entry goes to (`writing`): entries of an
area check in parallel, each in a process of its own. -/
def areaOf (c : Name) : String :=
  match c.componentsRev.head!.toString with
  | "divInt" | "divDouble" | "modDouble" | "power" => "Arith"
  | "elementary" => "Math"
  | "castDoubleBigint" | "castBigintDouble" | "castRoundedBigint" => "Casts"
  | _ => "Compare"

/-- DuckDB's surface, for the generator. -/
def spec : LiftGen.Spec DuckFn DuckType DuckAgg Semantics where
  surface := duckSurface
  surfaceE := Lean.mkConst ``duckSurface
  fnType := ``DuckFn
  aggType := ``DuckAgg
  semType := ``Semantics
  argsName := ``DuckFn.args
  evalName := ``DuckFn.eval
  hasName := ``DuckType.Has
  aggArgName := ``DuckAgg.arg
  aggEvalName := ``DuckAgg.eval
  refusedName := ``DuckFn.refused
  nativeName := ``Semantics.duckdb
  entryName := ``LiftEntry
  aggEntryName := ``AggEntry
  tableName := ``Lift
  of₁ := ``LiftEntry.of₁
  of₂ := ``LiftEntry.of₂
  parseName := ``LiftSearch.parse
  eqns := [``BinFn.apply, ``BinFn.issue, ``UnFn.apply, ``UnFn.issue, ``DuckFn.eval, ``DuckFn.evalOwn,
    ``nanCase]
  evalFn := evalDuckFn
  evalAgg := evalDuckAgg
  evalSem := evalSemantics
  tyE := toExpr
  aggE := toExpr
  refused := DuckFn.refused
  mark := DuckAgg.mark
  semName := Semantics.name
  native := fun s => s.name == "duckdb"
  fnSql := DuckFn.sql
  aggSql := DuckAgg.sql
  liftTac := LiftGen.liftTac lemmas
  aggTac := aggTac #[]
  noNanTac := noNanTac
  areaOf := areaOf
  generator := "engines/duckdb/Sverify/DuckDB/LiftSearch.lean"
  proofModule := "Sverify.DuckDB.LiftProof"
  searchModule := "Sverify.DuckDB.LiftSearch"
  opens := "open scoped Substrait.DuckDB\n\n"
  templateTac := "lift_template"
  aggTacSrc := "lift_agg"
  noNanTacSrc := "lift_noNan"

syntax (name := generateLift) "generate_lift " ident " : " term " using " "[" ident,* "]"
  " cache " ident (" writing " str)? : command

/-- `generate_lift L : s using [lemmas] cache c (writing dir)?`: the lift table
`L : Lift s`, with `L.coverage` and, when every function has an entry,
`L.total` (`LiftGen.generate`). -/
@[command_elab generateLift]
def elabGenerateLift : CommandElab := fun stx => do
  Generated.requireChecked "generate_lift"
  let extra ← (stx[6].getSepArgs).mapM fun i => liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
  let cacheName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[9])
  let writeDir : Option String := if stx[10].isNone then none else stx[10][1].isStrLit?
  let hints ← liftTermElabM (LiftGen.evalHints cacheName)
  LiftGen.generate spec stx[1].getId ⟨stx[3]⟩ extra (LiftGen.hintRows hints) writeDir

end LiftSearch
end Substrait
