import Sverify.Spark.Profile
import Sverify.Engines.LiftLemmas

/-!
# What Spark's SQL functions mean (#866 C)

The functions the Spark SQL lift (`sverify_spark.sql`) reads through a
generated entry (`Sverify.Spark.LiftSearch`), each at one signature, and what
Spark 4.3.0 computes for them under `SPARK_CONF` (ANSI on): the expression
`SparkFn.meaning` under `Profile.spark`, so what Spark computes is stated once,
by Spark's profile and its facts (ruling 288 F1). Lifted Spark SQL means
Spark's value (D54, D73).

The first slice: the double arithmetic, `/` of `BIGINT`s, the elementary
functions, `power` and `CAST(BIGINT AS DOUBLE)`. `CAST(DOUBLE AS BIGINT)`,
`sign`, `greatest`, `least` and the aggregates wait for their facts or rulings
(`866-C-spark-lean-lift-plan.md`); the lift refuses them under Spark.
-/

namespace Substrait

/-- Whose semantics a lifted Spark plan has: Spark's own. -/
inductive SparkSem where
  | spark
  deriving Repr, DecidableEq, Inhabited

def SparkSem.name : SparkSem → String
  | .spark => "spark"

/-- A Spark SQL type of the lifted functions' arguments and results. -/
inductive SparkType where
  | bigint | double
  deriving Repr, DecidableEq, Inhabited

/-- Values of the type: `NULL` or an integer; for a `DOUBLE`, every double,
`-0.0` and the negative NaN too (D31). -/
def SparkType.Has : SparkType → Value → Prop
  | _, .null => True
  | .double, .float c => ((FloatCode.negInf ≤ c ∧ c ≤ FloatCode.posInf) ∨ c = FloatCode.nan) ∨
      c = FloatCode.negZero ∨ c = FloatCode.negNan
  | .bigint, .int _ => True
  | _, _ => False

/-- Values of the types, one each. -/
def SparkType.HaveAll : List SparkType → List Value → Prop
  | [], [] => True
  | t :: ts, x :: xs => t.Has x ∧ HaveAll ts xs
  | _, _ => False

/-- The Substrait type. -/
def SparkType.substrait : SparkType → String
  | .bigint => "i64" | .double => "fp64"

/-- A Spark SQL function at one signature, with the fact that states what
Spark computes for it. -/
inductive SparkFn where
  /-- `a / b` of `BIGINT`s, a `DOUBLE`: Spark divides as doubles, and a zero
  divisor raises `DIVIDE_BY_ZERO` (spark-int-divide). -/
  | divInt
  /-- `a / b` of `DOUBLE`s: a zero divisor raises (spark-double-divide). -/
  | divDouble
  /-- `a % b` of `DOUBLE`s (spark-double-modulus). -/
  | modDouble
  /-- `a + b`, `a - b` and `a * b` of `DOUBLE`s: IEEE's NaN for `∞ - ∞` and
  `0 · ∞` (spark-double-arith). -/
  | addDouble | subDouble | mulDouble
  /-- `sqrt`, `exp`, `ln` (Spark's `log(x)`), `log10`, `log2` and the
  trigonometric functions of a `DOUBLE`: NaN outside the domain, NULL for a
  logarithm of `x ≤ 0` (spark-math-domain). -/
  | elementary (f : FMath)
  /-- `power(x, y)` of `DOUBLE`s: `StrictMath.pow` (spark-float-power-atan2). -/
  | power
  /-- `CAST(x AS DOUBLE)` of a `BIGINT`: the nearest double (spark-bigint-to-double). -/
  | castBigintDouble
  deriving Repr, DecidableEq, Inhabited

def SparkFn.all : List SparkFn :=
  [.divInt, .divDouble, .modDouble, .addDouble, .subDouble, .mulDouble] ++
    FMath.all.map .elementary ++ [.power, .castBigintDouble]

theorem SparkFn.mem_all (f : SparkFn) : f ∈ SparkFn.all := by
  cases f
  case elementary f => cases f <;> decide
  all_goals decide

/-- The function as Spark writes it, with its argument types: the key the lift
(`sverify_spark.sql`) looks it up by. -/
def SparkFn.sql : SparkFn → String
  | .divInt => "BIGINT / BIGINT" | .divDouble => "DOUBLE / DOUBLE"
  | .modDouble => "DOUBLE % DOUBLE"
  | .addDouble => "DOUBLE + DOUBLE" | .subDouble => "DOUBLE - DOUBLE"
  | .mulDouble => "DOUBLE * DOUBLE"
  | .elementary f => s!"{f.name}(DOUBLE)"
  | .power => "power(DOUBLE, DOUBLE)"
  | .castBigintDouble => "CAST(BIGINT AS DOUBLE)"

def SparkFn.args : SparkFn → List SparkType
  | .divInt => [.bigint, .bigint]
  | .divDouble | .modDouble | .addDouble | .subDouble | .mulDouble | .power => [.double, .double]
  | .elementary _ => [.double]
  | .castBigintDouble => [.bigint]

def SparkFn.result : SparkFn → SparkType
  | _ => .double

/-- Functions the model cannot state under the semantics, and why: none of
this slice. -/
def SparkFn.refused : SparkSem → SparkFn → Option String
  | _, _ => none

/-- **What a Spark function means, in the model's functions**, evaluated under
`Profile.spark` (`SparkFn.eval`). -/
def SparkFn.meaning : SparkFn → Expr
  | .divInt => .bin .fdiv (.un .itof (.field 0)) (.un .itof (.field 1))
  | .divDouble => .bin .fdiv (.field 0) (.field 1)
  | .modDouble => .bin .fmod (.field 0) (.field 1)
  | .addDouble => .bin .fadd (.field 0) (.field 1)
  | .subDouble => .bin .fsub (.field 0) (.field 1)
  | .mulDouble => .bin .fmul (.field 0) (.field 1)
  | .elementary f => .un (.fmath f) (.field 0)
  | .power => .bin .fpow (.field 0) (.field 1)
  | .castBigintDouble => .un .itof (.field 0)

variable [Boxes.Ambient]

/-- What the function gives for its arguments: its meaning under Spark's
profile. -/
def SparkFn.eval (_ : SparkSem) (f : SparkFn) (xs : List Value) : Outcome :=
  f.meaning.evalP Profile.spark xs

/-! ## Aggregates

None in this slice: Spark's `sum` and `avg` of doubles, and its `avg` of
integers, sum in double in the order rows arrive (spark-avg-int,
spark-avg-double), so they wait for a ruling on the set they give. -/

/-- A Spark aggregate at one signature: none yet. -/
inductive SparkAgg where

def SparkAgg.sql : SparkAgg → String := fun g => nomatch g
def SparkAgg.arg : SparkAgg → SparkType := fun g => nomatch g
def SparkAgg.result : SparkAgg → SparkType := fun g => nomatch g
def SparkAgg.eval : SparkSem → SparkAgg → List Value → Value := fun _ g => nomatch g
def SparkAgg.mark : SparkSem → SparkAgg → Option Nat := fun _ g => nomatch g

/-! ## What Spark's profile gives, for the lift's proofs

`Profile.spark` is the reference with `sparkBin` and `sparkUn` over it: the
proofs rewrite with these two equations and reduce `sparkBin`, `sparkUn` and
`sparkPow` on the constructors. -/

theorem SparkSQL.spark_bin (f : BinFn) (x y : Value) :
    Profile.spark.bin f x y = (sparkBin f x y).getD (Profile.reference.bin f x y) := rfl

theorem SparkSQL.spark_un (f : UnFn) (x : Value) :
    Profile.spark.un f x = (sparkUn f x).getD (Profile.reference.un f x) := rfl

end Substrait
