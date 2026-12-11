import Sverify.Spark.LiftSearch
import Sverify.Spark.Lift.Reference.Table

/-!
# The reference's lift refines Spark's SQL (#3120, D54)

D54 promises that SQL lifted under the reference (`semantics="portable"`) means the
dialect's value wherever the reference gives one. The entries of Spark's reference
table (`liftSparkReference`, generated) prove each template is the reference's meaning
of its Spark function (`SparkLiftEntry.agree`). This module proves the other half:
where the reference's meaning of a Spark function gives a value, Spark's gives the
same (`SparkFn.reference_refines_spark`), for every function the reference does not
refuse. So every entry of `liftSparkReference`, where it gives a value, gives Spark's
(`liftSparkReference_refines_spark`). DuckDB's is `DuckDB/LiftRefines.lean`.

`Profile.spark` is a diff against the reference (`sparkBin`, `sparkUn`). On the
functions the lift's meanings use (`+ - * / %` of doubles, the elementary functions,
the casts between `BIGINT` and `DOUBLE`) it differs only where the reference raises:
IEEE's NaN on `nanCase`, NaN or `NULL` off an elementary function's domain. `power`
is refused under the reference (`SparkFn.refused`): `power(1, ±∞)` is `1` there and
NaN on Spark (`pow_one_inf`, D40). The aggregates mean the same under both semantics.
-/

namespace Substrait

attribute [local instance] Boxes.Ambient.none

/-- The binary functions of doubles the lift's meanings use under the reference. -/
def BinFn.sparkLifted : BinFn → Bool
  | .fadd | .fsub | .fmul | .fdiv | .fmod => true
  | _ => false

/-- The unary functions the lift's meanings use. -/
def UnFn.sparkLifted : UnFn → Bool
  | .itof | .ftoi | .fmath _ => true
  | _ => false

/-- **Spark's binary function gives the reference's value wherever the reference
gives one**, on the functions of doubles the lift uses. -/
theorem SparkSQL.spark_bin_of_ref {f : BinFn} (hf : f.sparkLifted = true) {v w x : Value}
    (h : Profile.reference.bin f v w = .ok x) : Profile.spark.bin f v w = .ok x := by
  rw [SparkSQL.spark_bin]
  cases f <;> simp only [BinFn.sparkLifted, Bool.false_eq_true] at hf <;>
    cases v <;> cases w <;> simp only [sparkBin, Option.getD_none] <;> try exact h
  all_goals
    rename_i a b
    have h' := h
    simp only [LiftLemmas.ref_fadd_float, LiftLemmas.ref_fsub_float, LiftLemmas.ref_fmul_float,
      LiftLemmas.ref_fdiv_float, LiftLemmas.ref_fmod_float] at h'
    repeat' split
    all_goals first | (simp_all; done) | simpa using h

/-- **Spark's unary function gives the reference's value wherever the reference gives
one**, on the functions the lift uses. At the double `2⁶³` `Profile.spark` keeps the
reference's cast (`Spark.ftoiExcepted`). -/
theorem SparkSQL.spark_un_of_ref {f : UnFn} (hf : f.sparkLifted = true) {v x : Value}
    (h : Profile.reference.un f v = .ok x) : Profile.spark.un f v = .ok x := by
  rw [SparkSQL.spark_un]
  cases f <;> simp only [UnFn.sparkLifted, Bool.false_eq_true] at hf <;>
    cases v <;> simp only [sparkUn, Option.getD_none] <;> try exact h
  case fmath.float g c =>
    split
    · rename_i hn; simp [LiftLemmas.ref_fmath_float, hn] at h
    · simpa using h

/-- A unary step keeps the refinement. -/
theorem SparkSQL.evalP_un_of_ref {f : UnFn} (hf : f.sparkLifted = true) {a : Expr} {row : Row}
    (ha : ∀ x, a.evalP Profile.reference row = .ok x → a.evalP Profile.spark row = .ok x)
    {x : Value} (h : (Expr.un f a).evalP Profile.reference row = .ok x) :
    (Expr.un f a).evalP Profile.spark row = .ok x := by
  simp only [Expr.evalP] at h ⊢
  cases hr : a.evalP Profile.reference row with
  | error e => rw [hr] at h; cases h
  | ok y =>
    rw [hr] at h; rw [ha y hr]
    exact SparkSQL.spark_un_of_ref hf h

/-- A binary step keeps the refinement. -/
theorem SparkSQL.evalP_bin_of_ref {f : BinFn} (hf : f.sparkLifted = true) {a b : Expr} {row : Row}
    (ha : ∀ x, a.evalP Profile.reference row = .ok x → a.evalP Profile.spark row = .ok x)
    (hb : ∀ x, b.evalP Profile.reference row = .ok x → b.evalP Profile.spark row = .ok x)
    {x : Value} (h : (Expr.bin f a b).evalP Profile.reference row = .ok x) :
    (Expr.bin f a b).evalP Profile.spark row = .ok x := by
  simp only [Expr.evalP] at h ⊢
  cases hra : a.evalP Profile.reference row with
  | error e => rw [hra] at h; cases h
  | ok y =>
    cases hrb : b.evalP Profile.reference row with
    | error e => rw [hra, hrb] at h; cases h
    | ok z =>
      rw [hra, hrb] at h; rw [ha y hra, hb z hrb]
      exact SparkSQL.spark_bin_of_ref hf h

/-- **The reference's reading of a Spark function refines Spark's** (#3120): for a
function the reference does not refuse, a value the reference gives is Spark's. -/
theorem SparkFn.reference_refines_spark {f : SparkFn} (hr : f.refused .reference = none)
    {xs : List Value} {v : Value} (h : SparkFn.eval .reference f xs = .ok v) :
    SparkFn.eval .spark f xs = .ok v := by
  have fld : ∀ i x, (Expr.field i).evalP Profile.reference xs = .ok x →
      (Expr.field i).evalP Profile.spark xs = .ok x := fun _ _ h => h
  simp only [SparkFn.eval, SparkSem.profile] at h ⊢
  cases f <;> simp only [SparkFn.meaning] at h ⊢
  case divInt =>
    exact SparkSQL.evalP_bin_of_ref rfl (fun _ => SparkSQL.evalP_un_of_ref rfl (fld 0))
      (fun _ => SparkSQL.evalP_un_of_ref rfl (fld 1)) h
  case divDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case modDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case addDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case subDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case mulDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case elementary g => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h
  case power => simp [SparkFn.refused] at hr
  case castBigintDouble => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h
  case castDoubleBigint => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h

/-- **A lifted template that gives a value gives Spark's** (D54). -/
theorem SparkLiftEntry.refines_spark {f : SparkFn} (E : SparkLiftEntry .reference f)
    (hr : f.refused .reference = none) {xs : List Value} (hx : SparkType.HaveAll f.args xs)
    {v : Value} (h : E.tmpl.evalP Profile.reference xs = .ok v) :
    SparkFn.eval .spark f xs = .ok v := by
  have ha := E.agree xs hx
  simp only [h] at ha
  cases he : SparkFn.eval .reference f xs with
  | error _ => rw [he] at ha; exact ha.elim
  | ok w =>
    rw [he] at ha
    exact ha ▸ SparkFn.reference_refines_spark hr he

/-- **Every entry of the reference's Spark lift refines Spark** (#3120): the table holds
no function the reference refuses, so each of its templates, where it gives a value,
gives Spark's. -/
theorem liftSparkReference_refines_spark {f : SparkFn} {E : SparkLiftEntry .reference f}
    (hE : liftSparkReference.entry f = some E) {xs : List Value} (hx : SparkType.HaveAll f.args xs)
    {v : Value} (h : E.tmpl.evalP Profile.reference xs = .ok v) :
    SparkFn.eval .spark f xs = .ok v := by
  have hr : f.refused .reference = none := by
    cases f <;> first | rfl | simp [liftSparkReference] at hE
  exact E.refines_spark hr hx h

end Substrait
