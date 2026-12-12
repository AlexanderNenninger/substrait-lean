import Lean
import Sverify.Engines.LoweringSearch

/-!
# A lift entry and its proof, for any SQL surface (#866)

What the lift's generated modules are stated and proved with: a SQL surface
(`LiftSurface`), an entry for one of its functions (`LiftSurface.Entry`: the
template and the proof that it means what the function means) or aggregates
(`AggEntry`), a table of entries, and the tactic the entries' proofs run
(`LiftGen.liftTac`). The search that finds a template, and the parser it
reads candidates with, are in `engines/Sverify/Engines/LiftSearch.lean`.

This module imports no parser and no analysis. The generated entries read
it and not the search: they are among the slowest proofs to check, and an
edit to the parser would otherwise check them again (#3392). That the parser
reads an entry's JSON as its template is checked beside them, in a `Guards`
module of each generated table.
-/

namespace Substrait

/-- A SQL surface's functions as the lift sees them: functions `Fn` over
types `Ty`, aggregates `Agg`, and the semantics `Sem` they are read under. -/
structure LiftSurface (Fn Ty Agg Sem : Type) where
  /-- The function's arguments' types and its result's. -/
  args : Fn → List Ty
  result : Fn → Ty
  /-- What the function gives on its arguments under a semantics. -/
  eval : Sem → Fn → List Value → Outcome
  /-- The values of a type, and of a list of types, one each. -/
  Has : Ty → Value → Prop
  HaveAll : List Ty → List Value → Prop
  /-- An aggregate's argument type, result type, and value on a group. -/
  aggArg : Agg → Ty
  aggResult : Agg → Ty
  aggEval : Sem → Agg → List Value → Value
  /-- The semantics under which no measure of an aggregate's entry may have a
  domain error (`AggEntry.noNan`): the engine's own. -/
  Native : Sem → Prop
  /-- The type's Substrait name (`i64`, `fp64`), and whether it is a double. -/
  substrait : Ty → String
  isDouble : Ty → Bool
  /-- The sample values a candidate is first compared on. -/
  samples : Ty → List Value

namespace LiftSurface

variable {Fn Ty Agg Sem : Type} (L : LiftSurface Fn Ty Agg Sem)
section
/- The black boxes the reference evaluates engine functions with, the engine's (#1189): a
parameter of the entries, not an instance argument, so that an entry's fields read without the
engine's scope open. -/
variable {boxes : Boxes.Ambient}
include boxes

/-- A lift entry: the Substrait expression, as JSON over the arguments (field
references `0`, `1`, …), what the parser reads it as, and the proof that this
means what the surface's function means. -/
structure Entry (s : Sem) (f : Fn) where
  json : String
  tmpl : Expr
  agree : ∀ xs : List Value, L.HaveAll (L.args f) xs →
    (tmpl.evalP Profile.reference xs).Agree (L.eval s f xs)

/-- A lifted aggregate: measures over its argument (field `0`), and an
expression over their results (fields `0`, `1`, …) that finishes it, with the
proof that, on every group, this is what the surface's aggregate gives. -/
structure AggEntry (s : Sem) (g : Agg) where
  json : String
  measures : List Measure
  finish : Expr
  agree : ∀ vs : List Value, (∀ v ∈ vs, L.Has (L.aggArg g) v) →
    (finish.evalP Profile.reference (measures.map (·.eval (vs.map ([·]))))).Agree
      (.ok (L.aggEval s g vs))
  /-- Under the engine's own semantics no measure of the entry has a domain error on any group
  (`AggFn.makesNan`, D37). `agree` is about values only (`Measure.eval` carries no issue), so without
  this a plain `sum` would pass it (#341). Overflow to `±∞` and an integer `SUM` leaving its type
  stay inferred preconditions, and the argument expression's own issues are outside the statement. -/
  noNan : L.Native s → ∀ vs : List Value, (∀ v ∈ vs, L.Has (L.aggArg g) v) →
    measures.all (fun m => !m.fn.makesNan (m.inputs (vs.map ([·])))) = true

/-- A lift table: an entry for each function and aggregate under the
semantics, or none. -/
structure Table (s : Sem) where
  entry : (f : Fn) → Option (L.Entry (boxes := boxes) s f)
  agg : (g : Agg) → Option (L.AggEntry (boxes := boxes) s g)

end

end LiftSurface

namespace LiftGen

open Lean Meta Elab Command Term
open LoweringSearch (simpArgs)

/-! ## The proof tactic -/

/-- The lemmas a surface's proofs simplify with (`liftTac`): `ev` evaluates
both sides, `cheap` closes the entries whose two sides compute alike, `fin`
closes the goals left after the splits, `codes` are the special double codes'
values, which `omega` needs for `canon`'s cases, and `has` is the types'
membership, unfolded on the arguments. `once` runs both sides' evaluation as
far as it can without knowing which `-0.0` or NaN an argument is, so that the
cases below share the work; it is empty to skip the step. -/
structure Lemmas where
  once : Array Name := #[]
  ev : Array Name
  cheap : Array Name
  fin : Array Name
  codes : Array Name
  has : Name

set_option hygiene false in
/-- The proof tactic: split on the arguments' kinds (dropping those outside
their types), evaluate both sides (`once`, then in each of the doubles' cases),
split on the comparisons, and compute. -/
def liftTac (lem : Lemmas) (n : Nat) (extra : Array Name) : TermElabM Syntax := do
  let ev ← simpArgs (lem.ev ++ extra)
  let fin ← simpArgs (lem.fin ++ extra)
  let has := mkIdent lem.has
  -- A double is canonical, `-0.0` or the negative NaN: three cases.
  let intro ← if n == 1 then `(tactic| (intro x hx; cases x <;> simp (config := { failIfUnchanged := false }) only [$has:ident] at hx))
    else `(tactic| (intro x y hx hy; cases x <;> cases y <;> simp (config := { failIfUnchanged := false }) only [$has:ident] at hx hy))
  -- A double is canonical, `-0.0` or the negative NaN: three cases each (the
  -- names are the intro's: `hygiene` is off for this definition).
  let split3 ← if n == 1 then `(tactic| (all_goals try rcases hx with hx | rfl | rfl))
    else `(tactic| (all_goals try rcases hx with hx | rfl | rfl; all_goals try rcases hy with hy | rfl | rfl))
  let cheap ← simpArgs lem.cheap
  let onceArgs ← simpArgs lem.once
  let once ← if lem.once.isEmpty then `(tactic| skip)
    else `(tactic| all_goals simp (config := { failIfUnchanged := false }) only [$onceArgs,*])
  -- The special codes' values, for `omega` alone: as rewrite rules they
  -- would expand the constants into their numerals.
  let codes ← lem.codes.foldlM (fun acc c => `(tactic| ($acc:tactic; have := $(mkIdent c):ident)))
    (← `(tactic| skip))
  `(tactic| (
    $intro:tactic
    $once:tactic
    $split3:tactic
    all_goals try (simp only [$cheap,*]; exact Outcome.agree_refl _)
    all_goals have := FloatCode.negInf_lt_zero
    all_goals have := FloatCode.zero_lt_posInf
    all_goals have := FloatCode.posInf_lt_nan
    all_goals have := FloatCode.one_lt_posInf
    all_goals have := FloatCode.zero_lt_one
    -- `*`: the arguments' cases discharge `canon_of_has`.
    all_goals simp (config := { failIfUnchanged := false }) only [$ev,*, *, Int.reduceEq, Int.reduceLT,
      Int.reduceLE, Int.reduceNeg, Int.reduceAdd, Int.reduceSub, Nat.reduceEqDiff, decide_true,
      decide_false, Bool.not_true, Bool.not_false]
    iterate 16
      all_goals try
        lowering_split_decide <;>
          simp (config := { failIfUnchanged := false }) only [$(mkIdent `hd):ident, $ev,*, *,
            Int.reduceEq, Int.reduceLT, Int.reduceLE, Int.reduceNeg, decide_true, decide_false,
            Bool.not_true, Bool.not_false]
    all_goals (repeat' split)
    all_goals first
      | (simp_all [$fin,*]; done)
      | ($codes:tactic; omega)
      | (simp_all [Outcome.Agree, Issue.isError] <;> ($codes:tactic; omega))
      | (simp_all [$fin,*] <;> ($codes:tactic; omega))))

end LiftGen
end Substrait
