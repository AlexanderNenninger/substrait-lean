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
differs on `powOneInf`'s class too, where the reference's is `1` and Spark's NaN
(`pow_one_inf`, D40): the reference's meaning guards it (`SparkFn.meaningIn`, ruling
389), raising on `±∞ - ±∞` and giving NaN for a NaN exponent, Spark's value. The
aggregates mean the same under both semantics.
-/

namespace Substrait

attribute [local instance] Boxes.Ambient.none

/-- The binary functions the lift's meanings use under the reference: the arithmetic of
doubles, and `=` and `<`, which `Profile.spark` takes from the reference (`sign`). -/
def BinFn.sparkLifted : BinFn → Bool
  | .fadd | .fsub | .fmul | .fdiv | .fmod | .eq | .lt => true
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
    all_goals first
      | (simp_all; done)
      | (rename_i hn; by_cases hz : FloatCode.canon b = 0 <;> simp [hn, hz] at h'; done)
      | simpa using h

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

/-- Kleene's `OR` and `AND` of two booleans. -/
theorem SparkSQL.or3_bool (x y : Bool) : or3 (.bool x) (.bool y) = .bool (x || y) := by
  cases x <;> cases y <;> rfl

theorem SparkSQL.and3_bool (x y : Bool) : and3 (.bool x) (.bool y) = .bool (x && y) := by
  cases x <;> cases y <;> rfl

theorem SparkSQL.isTrue_bool (x : Bool) : (Value.bool x).isTrue = x := by cases x <;> rfl

theorem SparkSQL.isTrue_null : Value.null.isTrue = false := rfl

/-- The special codes, for `omega`. -/
theorem SparkSQL.codes : FloatCode.posInf = 2 * (FloatCode.maxMag : Int) + 3 ∧
    FloatCode.negInf = -(2 * (FloatCode.maxMag : Int) + 3) ∧
    FloatCode.negZero = -(2 * (FloatCode.maxMag : Int) + 6) ∧
    FloatCode.negNan = -(2 * (FloatCode.maxMag : Int) + 5) ∧
    FloatCode.nan = 2 * (FloatCode.maxMag : Int) + 5 ∧ 0 < FloatCode.one ∧
    FloatCode.one < FloatCode.posInf ∧ FloatCode.negOne = -FloatCode.one :=
  ⟨FloatCode.posInf_eq, FloatCode.negInf_eq, FloatCode.negZero_eq', FloatCode.negNan_eq',
    LiftLemmas.nan_eq, FloatCode.zero_lt_one, FloatCode.one_lt_posInf, LiftLemmas.negOne_eq⟩

theorem SparkSQL.canon_eq (c : Int) : FloatCode.canon c =
    if c = FloatCode.negZero then 0 else if c = FloatCode.negNan then FloatCode.nan else c := rfl

/-- `canon` keeps the infinities apart from every other code. -/
theorem SparkSQL.canon_isInf (b : Int) :
    (FloatCode.canon b == FloatCode.posInf || FloatCode.canon b == FloatCode.negInf) = isInfCode b := by
  have := SparkSQL.codes
  have := FloatCode.maxMag_pos
  rw [SparkSQL.canon_eq, isInfCode, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases h1 : b = FloatCode.negZero <;> by_cases h2 : b = FloatCode.negNan <;>
    simp only [h1, h2, ↓reduceIte] <;> constructor <;> intro h <;> omega

/-- **The guard is `powOneInf`'s class** on doubles (ruling 389, P1). -/
theorem SparkFn.powOneInfE_float (a b : Int) :
    SparkFn.powOneInfE.evalP Profile.reference [.float a, .float b] = .ok (.bool (powOneInf a b)) := by
  simp only [SparkFn.powOneInfE, Expr.evalP, List.getD_cons_zero, List.getD_cons_succ,
    Outcome.ok_bind, Lowering.ref_eq, Lowering.ref_or, Lowering.ref_and, BinFn.apply,
    LiftLemmas.canon_one, LiftLemmas.canon_negOne, FloatCode.canon_posInf, FloatCode.canon_negInf,
    LiftLemmas.canon_nan, SparkSQL.or3_bool, SparkSQL.and3_bool, SparkSQL.canon_isInf, powOneInf]

/-- Off `powOneInf`'s class Spark's `power` gives the reference's value wherever the
reference gives one. -/
theorem SparkSQL.spark_fpow_of_ref {a b : Int} (hp : powOneInf a b = false) {x : Value}
    (h : Profile.reference.bin .fpow (.float a) (.float b) = .ok x) :
    Profile.spark.bin .fpow (.float a) (.float b) = .ok x := by
  rw [SparkSQL.spark_bin]
  have h' := h
  rw [LiftLemmas.ref_fpow_float] at h'
  simp only [sparkBin, sparkPow, hp, Bool.false_eq_true, ↓reduceIte]
  by_cases hn : negInfPow a b
  · simp [hn] at h'
  · by_cases hc : nanCase .fpow a b
    · simp [hc] at h'
    · simp only [hn, hc, Bool.false_eq_true, ↓reduceIte, Option.getD_none]; exact h

/-- **On `powOneInf`'s class the guarded `power` gives Spark's NaN or raises**: `y - y`
raises on `±∞ - ±∞`, and is NaN for a NaN `y`, where `x` is `1`. -/
theorem SparkSQL.spark_fpow_of_class {a b : Int} (hp : powOneInf a b = true) {x : Value}
    (h : Profile.reference.bin .fsub (.float b) (.float b) = .ok x) :
    Profile.spark.bin .fpow (.float a) (.float b) = .ok x := by
  have := SparkSQL.codes
  have := FloatCode.maxMag_pos
  rw [LiftLemmas.ref_fsub_float] at h
  rw [SparkSQL.spark_bin]
  simp only [powOneInf, ← SparkSQL.canon_isInf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    at hp
  simp only [SparkSQL.canon_eq] at hp
  by_cases hb : b = FloatCode.posInf ∨ b = FloatCode.negInf
  · rcases hb with rfl | rfl <;> simp [nanCase] at h
  · have hb' : b = FloatCode.nan ∨ b = FloatCode.negNan := by
      by_cases h1 : b = FloatCode.negZero <;> by_cases h2 : b = FloatCode.negNan <;>
        simp only [h1, h2, ↓reduceIte] at hp <;> omega
    have ha : a = FloatCode.one := by
      by_cases h1 : a = FloatCode.negZero <;> by_cases h2 : a = FloatCode.negNan <;>
        by_cases h3 : b = FloatCode.negZero <;> by_cases h4 : b = FloatCode.negNan <;>
        simp only [h1, h2, h3, h4, ↓reduceIte] at hp <;> omega
    subst ha
    have hn : nanCase .fsub b b = false := by
      simp only [nanCase, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hv : FloatCode.fsub b b = FloatCode.nan := by
      simp only [FloatCode.fsub, FloatCode.subI, FloatCode.addI, FloatCode.isNanCode]
      rcases hb' with rfl | rfl <;> simp
    simp only [hn, hv, Bool.false_eq_true, ↓reduceIte] at h
    have hp' : powOneInf FloatCode.one b = true := by
      simp only [powOneInf, LiftLemmas.canon_one, beq_self_eq_true, Bool.true_or, Bool.true_and]
      rw [SparkSQL.canon_eq]; rcases hb' with rfl | rfl <;> simp <;> omega
    have h1 : FloatCode.one ≠ FloatCode.negInf := by omega
    have h2 : ¬ FloatCode.one < 0 := by omega
    have hi : negInfPow FloatCode.one b = false := by simp [negInfPow, h1]
    have hc : nanCase .fpow FloatCode.one b = false := by simp [nanCase, h2]
    simp only [sparkBin, sparkPow, hi, hc, hp', Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    exact h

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

/-- A conditional keeps the refinement: its condition gives the same value under both,
so the same branch runs. -/
theorem SparkSQL.evalP_ifThen_of_ref {c t e : Expr} {row : Row}
    (hc : ∀ x, c.evalP Profile.reference row = .ok x → c.evalP Profile.spark row = .ok x)
    (ht : ∀ x, t.evalP Profile.reference row = .ok x → t.evalP Profile.spark row = .ok x)
    (he : ∀ x, e.evalP Profile.reference row = .ok x → e.evalP Profile.spark row = .ok x)
    {x : Value} (h : (Expr.ifThen c t e).evalP Profile.reference row = .ok x) :
    (Expr.ifThen c t e).evalP Profile.spark row = .ok x := by
  simp only [Expr.evalP] at h ⊢
  cases hr : c.evalP Profile.reference row with
  | error err => rw [hr] at h; cases h
  | ok y =>
    rw [hr] at h; rw [hc y hr]
    cases hy : y.isTrue
    · simp only [Outcome.ok_bind, hy, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact he x h
    · simp only [Outcome.ok_bind, hy, ↓reduceIte] at h ⊢
      exact ht x h

theorem SparkType.haveAll_two {t u : SparkType} :
    ∀ {xs : List Value}, SparkType.HaveAll [t, u] xs → ∃ a b, xs = [a, b] ∧ t.Has a ∧ u.Has b
  | [a, b], h => ⟨a, b, rfl, by simpa [SparkType.HaveAll] using h⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => by simp [SparkType.HaveAll] at h

-- The `NULL` cases of `power` below share one `simp only` set, each case using part of it.
set_option linter.unusedSimpArgs false in
/-- **The reference's reading of a Spark function refines Spark's** (#3120): for a
function the reference does not refuse, on arguments of its types, a value the
reference gives is Spark's. -/
theorem SparkFn.reference_refines_spark {f : SparkFn} (_ : f.refused .reference = none)
    {xs : List Value} (hx : SparkType.HaveAll f.args xs) {v : Value}
    (h : SparkFn.eval .reference f xs = .ok v) : SparkFn.eval .spark f xs = .ok v := by
  have fld : ∀ i x, (Expr.field i).evalP Profile.reference xs = .ok x →
      (Expr.field i).evalP Profile.spark xs = .ok x := fun _ _ h => h
  have lit : ∀ v x, (Expr.lit v).evalP Profile.reference xs = .ok x →
      (Expr.lit v).evalP Profile.spark xs = .ok x := fun _ _ h => h
  simp only [SparkFn.eval, SparkSem.profile] at h ⊢
  cases f <;> simp only [SparkFn.meaningIn, SparkFn.meaning] at h ⊢
  case divInt =>
    exact SparkSQL.evalP_bin_of_ref rfl (fun _ => SparkSQL.evalP_un_of_ref rfl (fld 0))
      (fun _ => SparkSQL.evalP_un_of_ref rfl (fld 1)) h
  case divDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case modDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case addDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case subDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case mulDouble => exact SparkSQL.evalP_bin_of_ref rfl (fld 0) (fld 1) h
  case elementary g => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h
  case castBigintDouble => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h
  case castDoubleBigint => exact SparkSQL.evalP_un_of_ref rfl (fld 0) h
  case sign =>
    -- Each `CASE` from the outside in: `h` fixes its parts, then each part refines.
    refine SparkSQL.evalP_ifThen_of_ref ?_ (fld 0) ?_ h
    · exact fun _ => SparkSQL.evalP_bin_of_ref rfl (fld 0) (lit _)
    intro _ h
    refine SparkSQL.evalP_ifThen_of_ref ?_ (lit _) ?_ h
    · exact fun _ => SparkSQL.evalP_bin_of_ref rfl (fld 0) (lit _)
    intro _ h
    refine SparkSQL.evalP_ifThen_of_ref ?_ (lit _) (fld 0) h
    exact fun _ => SparkSQL.evalP_bin_of_ref rfl (lit _) (fld 0)
  case power =>
    obtain ⟨a, b, rfl, ha, hb⟩ := SparkType.haveAll_two hx
    cases a <;> cases b <;> simp only [SparkType.Has] at ha hb
    case float.float a b =>
      simp only [Expr.evalP, List.getD_cons_zero, List.getD_cons_succ, Outcome.ok_bind,
        SparkFn.powOneInfE_float, Value.isTrue] at h ⊢
      cases hp : powOneInf a b
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        exact SparkSQL.spark_fpow_of_ref hp h
      · simp only [hp, ↓reduceIte] at h
        exact SparkSQL.spark_fpow_of_class hp h
    -- A `NULL` argument: the guard is not true (each disjunct reads it in an `=`), and
    -- `power` is `NULL` under both.
    all_goals
      simp only [SparkFn.powOneInfE, Expr.evalP, List.getD_cons_zero, List.getD_cons_succ,
        Outcome.ok_bind, Lowering.ref_eq, Lowering.ref_or, Lowering.ref_and, isTrue_or3,
        isTrue_and3, BinFn.apply, SparkSQL.isTrue_bool, SparkSQL.isTrue_null, Bool.false_and,
        Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        LiftLemmas.ref_fpow_null_l, LiftLemmas.ref_fpow_null_r] at h ⊢
      rw [SparkSQL.spark_bin]
      simpa [sparkBin, LiftLemmas.ref_fpow_null_l, LiftLemmas.ref_fpow_null_r] using h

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
    exact ha ▸ SparkFn.reference_refines_spark hr hx he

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

/-! ## `power` at its class (ruling 389, P4) -/

section
attribute [local instance] Boxes.Ambient.none
private def pw (s : SparkSem) (x y : Int) : Outcome := SparkFn.eval s .power [.float x, .float y]
-- `power(1, ∞)`: Spark's NaN; the reference's reading raises (`∞ - ∞`).
#guard match pw .spark FloatCode.one FloatCode.posInf with | .ok (.float c) => c == FloatCode.nan | _ => false
#guard match pw .reference FloatCode.one FloatCode.posInf with | .error _ => true | _ => false
#guard match pw .reference FloatCode.negOne FloatCode.negInf with | .error _ => true | _ => false
-- `power(1, NaN)`: NaN under both.
#guard match pw .reference FloatCode.one FloatCode.nan with | .ok (.float c) => c == FloatCode.nan | _ => false
#guard match pw .reference FloatCode.one FloatCode.negNan with | .ok (.float c) => c == FloatCode.nan | _ => false
-- Off the class, as Spark: `power(3, 2)` is `9`, `power(-1, 2)` is `1`.
#guard match pw .reference (FloatCode.ofFloat 3) (FloatCode.ofFloat 2) with
  | .ok (.float c) => c == FloatCode.ofFloat 9 | _ => false
#guard match pw .reference FloatCode.negOne (FloatCode.ofFloat 2) with
  | .ok (.float c) => c == FloatCode.one | _ => false
end

end Substrait
