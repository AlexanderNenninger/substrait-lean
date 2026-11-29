import Sverify.Polars.Profile
import Sverify.Polars.Lowering
import Sverify.Polars.LoweringLemmas
import Sverify.Engines.LoweringRaises
import Sverify.Engines.LoweringBounds
import Sverify.Polars.Tables
import Sverify.Engines.Sound

/-!
# Polars's Engine value (#900)

`Engine.polars` runs the plan lowered by the generated table
(`Lowering.polars`, #271) with Polars's functions, `Polars.impl`:
`Profile.polars`'s value wherever the profile gives one, and Polars's own
result where the profile keeps the reference's raise (ruling 255): a wrapped
integer, `NULL` for a zero divisor, NaN. `Polars.impl_within` proves those
within Polars's table, and `Engine.polars_sound` that the run is sound under
`Engine.PolarsSide` (ruling 277's form): guard-free for a plan lowered by
exact entries (`Rel.polars_sound`), and with every guard kept where the
lowered plan does not raise (`Rel.polars_sound_or_raises`).
-/

namespace Substrait

/-- The options at which `Polars.impl_within` uses Polars's table. -/
def Profile.polarsExtras : List (Functions.Ctor × String) :=
  [(.bin .add, "overflow"), (.bin .sub, "overflow"), (.bin .mul, "overflow"),
   (.bin .idiv, "on_division_by_zero"), (.bin .imod, "on_division_by_zero"),
   (.bin .idiv, "division_type"), (.bin .imod, "division_type"), (.bin .dmod, "division_type"),
   (.bin .fpow, "on_domain_error"), (.bin .fatan2, "on_domain_error"), (.bin .fadd, "nan_creation"), (.bin .fsub, "nan_creation"),
   (.bin .fmul, "nan_creation"), (.bin .fdiv, "nan_creation"), (.bin .fmod, "nan_creation")]

theorem Profile.polars_extras :
    (Profile.polarsExtras.all fun p => extraAtB Profile.polars.table p.1 p.2) = true := by
  decide

variable [Boxes.Ambient]

namespace Polars

/-- **Polars's own result where its profile raises** (D21: `Profile.polars`
keeps the reference's raise there): integer `+ - *` wrap around
(polars-int-arith), integer `//` and `%` by zero are `NULL`
(polars-int-divide, polars-int-modulus), and double operations are IEEE's, NaN
for `∞ - ∞`, `0 · ∞`, `∞ / ∞` and `power`'s domain (polars-double-arith),
and `±π` for `atan2` of a zero and a negative `x` (polars-atan2, D76).
Elsewhere the reference's function: no call reaches it where the profile
gives a value. -/
def errBin : BinFn → Value → Value → Value
  | .add, .int a, .int b => .int (wrap64 (a + b))
  | .sub, .int a, .int b => .int (wrap64 (a - b))
  | .mul, .int a, .int b => .int (wrap64 (a * b))
  | .idiv, .int a, .int b => if b = 0 then .null else BinFn.apply .idiv (.int a) (.int b)
  | .imod, .int a, .int b => if b = 0 then .null else BinFn.apply .imod (.int a) (.int b)
  -- `atan2` of a zero and a negative `x` is `±π` (`arctan2`, polars-atan2), where
  -- the reference raises (D76).
  | .fatan2, .float a, .float b =>
    if FloatCode.canon a = 0 ∧ FloatCode.canon b < 0 then .float (FloatCode.lift₂ Float.atan2 a b)
    else BinFn.apply .fatan2 (.float a) (.float b)
  | f, .float a, .float b =>
    if nanCase f a b then .float FloatCode.nan else f.apply (.float a) (.float b)
  | f, v, w => f.apply v w

/-- Polars's functions on the error side: `errBin`, and the reference's unary
ones. -/
def errImpl : Impl := ⟨UnFn.apply, errBin⟩

end Polars

/-- The functions at which `Polars.impl` is not `Profile.polars`'s value
(ruling 259): `%` of doubles. Polars computes it as `x - y * floor(x / y)`
(polars-double-modulus, `Profile.polars_fmod`), which rounds twice where the
reference's `fmod` is exact, and no option of `fp.mod` allows that; Polars's
lowering refuses it (`Lowering.polars_no_fmod`), so no run calls it. The inputs
where the two differ are `Polars.fmodExcepted`. -/
def Polars.implExceptions : List BinFn := [.fmod]

/-- **P2 (ruling 290)**: the inputs where `Polars.impl` keeps the reference's `fmod` though
Polars computes another value. Polars's own `%` of doubles is `Profile.polars`'s
`floorFmodT`, `x - y * floor(x / y)` with each operation rounded, and `Polars.errBin` where
that raises (polars-double-modulus): it floors where `fmod` truncates (`5.5 % -2` is `-0.5`,
`fmod` gives `1.5`), rounds twice where `fmod` is exact (`1e20 % 3.0` is `0.0`, `fmod` gives
`2.0`), and gives `0.0` where `fmod` keeps the dividend's `-0.0`. These inputs are the
smallest set (P5): everywhere else the reference's value is Polars's own
(`Polars.impl_fmod_of_not_excepted`). The fact shows Polars's `%` returns at every input,
NaN for a zero divisor and for a finite `x % ±∞`, `±∞` where an intermediate overflows (P6),
and the lowering never calls it (`Lowering.polars_no_fmod`, P1). -/
def Polars.fmodExcepted (x y : Value) : Bool :=
  (Profile.polars.okImplOr Polars.errImpl).bin .fmod x y != BinFn.fmod.apply x y

/-- **Polars's functions**: `Profile.polars`'s value wherever the profile gives
one, Polars's own (`Polars.errImpl`) where it raises (ruling 255). The value
side is stated once, in the profile. At `Polars.implExceptions` the value is
the reference's, for a call no lowered plan makes (ruling 259), and it differs from
Polars's own only at `Polars.fmodExcepted` (ruling 290). -/
def Polars.impl : Impl :=
  ⟨(Profile.polars.okImplOr Polars.errImpl).un, fun f v w =>
    if f ∈ Polars.implExceptions then f.apply v w
    else (Profile.polars.okImplOr Polars.errImpl).bin f v w⟩

/-- **P5 (ruling 290)**: off `Polars.fmodExcepted`, `Polars.impl`'s `%` of doubles is Polars's
own, so the exception covers only the inputs where Polars's value differs. -/
theorem Polars.impl_fmod_of_not_excepted {x y : Value} (h : Polars.fmodExcepted x y = false) :
    Polars.impl.bin .fmod x y = (Profile.polars.okImplOr Polars.errImpl).bin .fmod x y := by
  have hm : BinFn.fmod ∈ Polars.implExceptions := by simp [Polars.implExceptions]
  show (if BinFn.fmod ∈ Polars.implExceptions then BinFn.fmod.apply x y
    else (Profile.polars.okImplOr Polars.errImpl).bin .fmod x y) = _
  simp only [hm, ↓reduceIte]
  exact ((bne_eq_false_iff_eq).1 h).symm

-- Ruling 290's P2, by polars-double-modulus's examples: Polars's `%` floors, rounds twice
-- and gives one zero where `fmod` differs, and agrees elsewhere.
#guard letI := Boxes.Ambient.none
  let d (f : Float) : Value := .float (FloatCode.ofFloat f)
  Polars.fmodExcepted (d 5.5) (d (-2.0)) && Polars.fmodExcepted (d 1e20) (d 3.0) &&
    Polars.fmodExcepted (d (-4.0)) (d 2.0) && !Polars.fmodExcepted (d 5.5) (d 2.0) &&
    !Polars.fmodExcepted (d 7.0) (d 0.5)

/-- `Polars.impl` is the profile's functions with Polars's error side, at every
call but `Polars.implExceptions`'. -/
theorem Polars.impl_agreeOn {cs : List Functions.Ctor}
    (h : ∀ f ∈ Polars.implExceptions, Functions.Ctor.bin f ∉ cs) :
    Impl.AgreeOn cs Polars.impl (Profile.polars.okImplOr Polars.errImpl) := by
  refine ⟨fun _ _ _ => rfl, fun f hf v w => ?_⟩
  have : f ∉ Polars.implExceptions := fun hx => h f hx hf
  simp only [Polars.impl, this, ↓reduceIte]

/-- **Polars's own results on the error side are within its table**: wrapping
`+ - *` past 64 bits (`overflow`), `//` and `%` by zero
(`on_division_by_zero`), and NaN for `∞ - ∞`, `0 · ∞`, `∞ / ∞`
(`nan_creation`), each in its option's scope (D34). -/
theorem Polars.errBin_within (f : BinFn) (v w : Value) :
    Polars.errBin f v w = f.apply v w ∨ CallExtra Profile.polars.table (.bin f) [v, w] := by
  have ovf : ∀ {f : BinFn} {a b : Int}, f.issue (.int a) (.int b) = some .wraps →
      extraAtB Profile.polars.table (.bin f) "overflow" = true →
      CallExtra Profile.polars.table (.bin f) [.int a, .int b] := fun hi hx =>
    callExtra_of_at hx (by simp [optionScope, Functions.Ctor.issue, BinFn.issueAll, hi])
  have zero : ∀ {f : BinFn} {a : Int}, extraAtB Profile.polars.table (.bin f)
      "on_division_by_zero" = true →
      CallExtra Profile.polars.table (.bin f) [.int a, .int 0] := fun hx =>
    callExtra_of_at hx (by simp [optionScope, divisorZero])
  have wrap : ∀ {f : BinFn} {a b r : Int}, f.apply (.int a) (.int b) = .int r →
      extraAtB Profile.polars.table (.bin f) "overflow" = true →
      f.issue (.int a) (.int b) = wrapIf r →
      Value.int (Polars.wrap64 r) = f.apply (.int a) (.int b) ∨
        CallExtra Profile.polars.table (.bin f) [.int a, .int b] := by
    intro f a b r hr hx hi
    by_cases h64 : inI64 r = true
    · exact .inl (by rw [hr, Polars.wrap64_of_inI64 h64])
    · exact .inr (ovf (by rw [hi]; simp [wrapIf, h64]) hx)
  unfold Polars.errBin
  split
  · exact wrap rfl (extraAt_of_all Profile.polars_extras (by decide)) (by simp [BinFn.issue, wrapNum, BinFn.apply, Value.numOf?])
  · exact wrap rfl (extraAt_of_all Profile.polars_extras (by decide)) (by simp [BinFn.issue, wrapNum, BinFn.apply, Value.numOf?])
  · exact wrap rfl (extraAt_of_all Profile.polars_extras (by decide)) (by simp [BinFn.issue, wrapNum, BinFn.apply, Value.numOf?])
  · rename_i a b
    split
    · rename_i hb; subst hb; exact .inr (zero (extraAt_of_all Profile.polars_extras (by decide)))
    · exact .inl rfl
  · rename_i a b
    split
    · rename_i hb; subst hb; exact .inr (zero (extraAt_of_all Profile.polars_extras (by decide)))
    · exact .inl rfl
  · rename_i a b
    split
    · rename_i hz
      right
      refine callExtra_of_at (o := "on_domain_error") (extraAt_of_all Profile.polars_extras (by decide)) ?_
      have : BinFn.issue .fatan2 (.float a) (.float b) = some .domain := by
        simp [BinFn.issue, domainIssue, atan2?, hz.1, Int.le_of_lt hz.2]
      simp [optionScope, Functions.Ctor.issue, BinFn.issueAll, this]
    · exact .inl rfl
  · rename_i a b _
    split
    · rename_i hn
      -- IEEE division's NaN is its own value (D39).
      by_cases hi : f = .fdivIeee
      · subst hi; left; simp only [BinFn.apply, fdiv_of_nanCase_ieee hn]
      right
      -- `power` has no `nan_creation`: its NaN is a domain error's.
      by_cases hp : f = .fpow
      · subst hp
        refine callExtra_of_at (o := "on_domain_error") (extraAt_of_all Profile.polars_extras (by decide)) ?_
        have : BinFn.issue .fpow (.float a) (.float b) = some .domain := by
          simp only [BinFn.issue, nanIssue, hn]; split <;> rfl
        simp [optionScope, Functions.Ctor.issue, BinFn.issueAll, this]
      · refine callExtra_of_at (o := "nan_creation") ?_ (by simp [optionScope, hn])
        cases f <;> simp [nanCase] at hn <;> first | exact extraAt_of_all Profile.polars_extras (by decide) | exact absurd rfl hp | exact absurd rfl hi
    · exact .inl rfl
  · exact .inl rfl

/-- **`Profile.polars`'s unary functions are within Polars's table** (S1,
ruling 235): each is the reference's, but `round` and `ceil`'s IEEE `-0.0`
for a negative value that rounds to zero, in the scope of `round_zero_sign`,
which Polars's table allows (`IEEE`, D34), and a double cast to a decimal and
a decimal cast to a smaller scale, in the scope of `decimal_rescale`
(`TIE_TO_EVEN`, ruling 278 and its addendum). -/
theorem Profile.polars_un_within (f : UnFn) (v w : Value) (h : Profile.polars.un f v = .ok w) :
    w = f.apply v ∨ CallExtra Profile.polars.table (.un f) [v] := by
  have hx : ∀ g : UnFn, g = .fround ∨ g = .froundEven ∨ g = .fceil →
      extraAtB Profile.polars.table (.un g) "round_zero_sign" = true := by
    rintro g (rfl | rfl | rfl) <;> decide
  cases hf : f.polarsTmpl with
  | none => simp only [Profile.polars, hf] at h; exact .inl (raiseIf_ok h)
  | some t =>
    have hfc : f = .fround ∨ f = .froundEven ∨ f = .fceil ∨ (∃ d, f = .froundTo d) ∨
        (∃ s, f = .ftod s) ∨ ∃ k, f = .dround k := by
      cases f <;> simp only [UnFn.polarsTmpl, reduceCtorEq] at hf <;> simp
    rcases hfc with rfl | rfl | rfl | ⟨d, rfl⟩ | ⟨s, rfl⟩ | ⟨k, rfl⟩
    · cases v
      case float c =>
        rw [Profile.polars_un_negZero (f := .fround) rfl (fun _ => rfl) FloatCode.round_negZero
          FloatCode.round_negNan (fun _ h => FloatCode.canon_round h)] at h
        by_cases hc : c < 0 ∧ FloatCode.round c = 0
        · simp only [hc, and_self, ↓reduceIte, Option.getD_some, Except.ok.injEq] at h
          subst h
          exact .inr (callExtra_of_at (hx _ (.inl rfl)) (by
            simp [optionScope, Functions.Ctor.result, UnFn.apply, Value.hasZero,
              FloatCode.isZeroCode, hc.2]))
        · simp only [hc, ↓reduceIte, Option.getD_none, Except.ok.injEq] at h
          exact .inl (by rw [← h]; rfl)
      all_goals exact .inl (raiseIf_ok ((Profile.polars_un_not_float _ _ (fun _ h => by cases h)
        (fun _ h => by cases h)).symm.trans h))
    · cases v
      case float c =>
        rw [Profile.polars_un_negZero (f := .froundEven) rfl (fun _ => rfl) FloatCode.roundEven_negZero
          FloatCode.roundEven_negNan (fun _ h => FloatCode.canon_roundEven h)] at h
        by_cases hc : c < 0 ∧ FloatCode.roundEven c = 0
        · simp only [hc, and_self, ↓reduceIte, Option.getD_some, Except.ok.injEq] at h
          subst h
          exact .inr (callExtra_of_at (hx _ (.inr (.inl rfl))) (by
            simp [optionScope, Functions.Ctor.result, UnFn.apply, Value.hasZero,
              FloatCode.isZeroCode, hc.2]))
        · simp only [hc, ↓reduceIte, Option.getD_none, Except.ok.injEq] at h
          exact .inl (by rw [← h]; rfl)
      all_goals exact .inl (raiseIf_ok ((Profile.polars_un_not_float _ _ (fun _ h => by cases h)
        (fun _ h => by cases h)).symm.trans h))
    · cases v
      case float c =>
        rw [Profile.polars_un_negZero (f := .fceil) rfl (fun _ => rfl) FloatCode.ceil_negZero
          FloatCode.ceil_negNan (fun _ h => FloatCode.canon_ceil h)] at h
        by_cases hc : c < 0 ∧ FloatCode.ceil c = 0
        · simp only [hc, and_self, ↓reduceIte, Option.getD_some, Except.ok.injEq] at h
          subst h
          exact .inr (callExtra_of_at (hx _ (.inr (.inr rfl))) (by
            simp [optionScope, Functions.Ctor.result, UnFn.apply, Value.hasZero,
              FloatCode.isZeroCode, hc.2]))
        · simp only [hc, ↓reduceIte, Option.getD_none, Except.ok.injEq] at h
          exact .inl (by rw [← h]; rfl)
      all_goals exact .inl (raiseIf_ok ((Profile.polars_un_not_float _ _ (fun _ h => by cases h)
        (fun _ h => by cases h)).symm.trans h))
    · -- `round(x, d)` reads the row of `round` (`Ctor.key`), whatever its digits.
      have hxd : extraAtB Profile.polars.table (.un (.froundTo d)) "round_zero_sign" = true := by
        show extraAtB Profile.polars.table (.un (.froundTo 0)) "round_zero_sign" = true
        decide
      have hd : -308 ≤ d := by
        rcases Int.lt_or_le d (-308) with hlt | hle
        · simp [UnFn.polarsTmpl, hlt] at hf
        · exact hle
      have hft : (UnFn.froundTo d).polarsTmpl = some (Polars.negZeroT (.froundTo d)) := by
        simp [UnFn.polarsTmpl]; omega
      cases v
      case float c =>
        rw [Profile.polars_un_negZero (f := .froundTo d) hft (fun _ => rfl) (FloatCode.roundTo_negZero hd)
          (FloatCode.roundTo_negNan d) (fun _ h => FloatCode.canon_roundTo d h)] at h
        by_cases hc : c < 0 ∧ FloatCode.roundTo d c = 0
        · simp only [hc, and_self, ↓reduceIte, Option.getD_some, Except.ok.injEq] at h
          subst h
          exact .inr (callExtra_of_at hxd (by
            simp [optionScope, Functions.Ctor.result, UnFn.apply, Value.hasZero,
              FloatCode.isZeroCode, hc.2]))
        · simp only [hc, ↓reduceIte, Option.getD_none, Except.ok.injEq] at h
          exact .inl (by rw [← h]; rfl)
      all_goals exact .inl (raiseIf_ok ((Profile.polars_un_not_float _ _ (fun _ h => by cases h)
        (fun _ h => by cases h)).symm.trans h))
    · -- Every double cast to a decimal is in `decimal_rescale`'s scope.
      have hd : extraAtB Profile.polars.table (.un (.ftod s)) "decimal_rescale" = true :=
        (show extraAtB Profile.polars.table (.un (.ftod 0)) "decimal_rescale" = true by decide)
      exact .inr (callExtra_of_at hd (by simp [optionScope]))
    · -- Every decimal cast to a smaller scale is in `decimal_rescale`'s scope.
      have hd : extraAtB Profile.polars.table (.un (.dround k)) "decimal_rescale" = true :=
        (show extraAtB Profile.polars.table (.un (.dround 0)) "decimal_rescale" = true by decide)
      exact .inr (callExtra_of_at hd (by simp [optionScope]))

/-! ## `Profile.polars`'s binary functions are within Polars's table (S1) -/

/-- Where a profile function with a template gives a value, it is the
template's value in Lean's functions. -/
theorem Profile.polars_bin_ok {f : BinFn} {t : Expr} (ht : f.polarsTmpl = some t) {x y v : Value}
    (h : Profile.polars.bin f x y = .ok v) : v = t.eval [x, y] := by
  simp only [Profile.polars, ht] at h
  exact Expr.evalP_reference_ok h

theorem Polars.apply_add_int (x y : Int) : BinFn.apply .add (.int x) (.int y) = .int (x + y) := rfl
theorem Polars.apply_sub_int (x y : Int) : BinFn.apply .sub (.int x) (.int y) = .int (x - y) := rfl
theorem Polars.apply_idiv_ne {x y : Int} (hy : y ≠ 0) :
    BinFn.apply .idiv (.int x) (.int y) = .int (x.tdiv y) := by
  simp [BinFn.apply, hy]
theorem Polars.apply_imod_ne {x y : Int} (hy : y ≠ 0) :
    BinFn.apply .imod (.int x) (.int y) = .int (x.tmod y) := by
  simp [BinFn.apply, hy]
theorem Polars.apply_idiv_zero (x : Int) : BinFn.apply .idiv (.int x) (.int 0) = .null := by
  simp [BinFn.apply]
theorem Polars.apply_imod_zero (x : Int) : BinFn.apply .imod (.int x) (.int 0) = .null := by
  simp [BinFn.apply]
theorem Polars.apply_add_null_l (v : Value) : BinFn.apply .add .null v = .null := by
  cases v <;> rfl
theorem Polars.apply_add_null_r (v : Value) : BinFn.apply .add v .null = .null := by
  cases v <;> rfl
theorem Polars.apply_sub_null_r (v : Value) : BinFn.apply .sub v .null = .null := by
  cases v <;> rfl

/-- The floored quotient of integers, in Lean's functions: `NULL` by zero, else
`fdiv`. -/
theorem Polars.floorDivT_eval (a b : Int) :
    Polars.floorDivT.eval [.int a, .int b] = if b = 0 then .null else .int (a.fdiv b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [Polars.floorDivT, Expr.floorDivOf, Expr.eval, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, ↓reduceIte, Polars.apply_add_int,
      Polars.apply_sub_int, Polars.apply_idiv_zero, Polars.apply_add_null_l, ite_self]
  · simp only [hb, ↓reduceIte, Polars.floorDivT, Expr.floorDivOf, Expr.eval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Polars.apply_lt_int,
      Polars.apply_add_int, Polars.apply_sub_int, Polars.apply_idiv_ne hb, Polars.isTrue_bool,
      decide_eq_true_eq]
    by_cases c1 : a < 0 ∧ 0 < b
    · simp only [c1.1, c1.2, ↓reduceIte, (Polars.fdiv_fmod_neg_pos c1.1 c1.2).1]
    by_cases c2 : 0 < a ∧ b < 0
    · simp only [show ¬a < 0 by omega, c2.1, c2.2, ↓reduceIte,
        (Polars.fdiv_fmod_pos_neg c2.1 c2.2).1]
    · rw [(Polars.fdiv_fmod_same c1 c2).1]
      by_cases d1 : a < 0 <;> by_cases d2 : 0 < b <;> by_cases d3 : b < 0 <;>
        by_cases d4 : 0 < a <;> simp only [d1, d2, d3, d4, ↓reduceIte] <;> omega

/-- The floored remainder of integers, in Lean's functions. -/
theorem Polars.floorModT_eval (a b : Int) :
    Polars.floorModT.eval [.int a, .int b] = if b = 0 then .null else .int (a.fmod b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [Polars.floorModT, Expr.floorModOf, Expr.eval, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, ↓reduceIte, Polars.apply_add_int,
      Polars.apply_sub_int, Polars.apply_imod_zero, Polars.apply_add_null_l,
      Polars.apply_sub_null_r, ite_self]
  · simp only [hb, ↓reduceIte, Polars.floorModT, Expr.floorModOf, Expr.eval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Polars.apply_lt_int,
      Polars.apply_add_int, Polars.apply_sub_int, Polars.apply_imod_ne hb, Polars.isTrue_bool,
      decide_eq_true_eq]
    by_cases c1 : a < 0 ∧ 0 < b
    · have hn : (-1 - a).tmod b = -(a + 1).tmod b := by
        rw [show -1 - a = -(a + 1) by omega, Int.neg_tmod]
      simp only [c1.1, c1.2, ↓reduceIte, (Polars.fdiv_fmod_neg_pos c1.1 c1.2).2, hn,
        Value.int.injEq]
      omega
    by_cases c2 : 0 < a ∧ b < 0
    · simp only [show ¬a < 0 by omega, c2.1, c2.2, ↓reduceIte,
        (Polars.fdiv_fmod_pos_neg c2.1 c2.2).2]
    · rw [(Polars.fdiv_fmod_same c1 c2).2]
      by_cases d1 : a < 0 <;> by_cases d2 : 0 < b <;> by_cases d3 : b < 0 <;>
        by_cases d4 : 0 < a <;> simp only [d1, d2, d3, d4, ↓reduceIte] <;> omega

omit [Boxes.Ambient] in
/-- A floored quotient or remainder is the truncated one, or the call is in
`division_type`'s scope (`floorDiffers`: the signs differ and the division is
not exact). -/
theorem Polars.floorDiffers_unscaled {v w : Value} {a b : Int} (hv : v.unscaled? = some a)
    (hw : w.unscaled? = some b) :
    floorDiffers [v, w] = (decide (a * b < 0) && a.tmod b != 0) := by
  cases v <;> cases w <;> simp_all [floorDiffers]

omit [Boxes.Ambient] in
theorem Polars.floor_or_differs {a b : Int} (h : floorDiffers [.int a, .int b] = false) :
    a.fdiv b = a.tdiv b ∧ a.fmod b = a.tmod b := by
  have hd : a * b < 0 → b ∣ a := fun hab => by
    simp only [floorDiffers, hab, decide_true, Bool.true_and, bne_eq_false_iff_eq] at h
    exact Int.dvd_of_tmod_eq_zero h
  have hdv : b ∣ a → a.fdiv b = a.tdiv b ∧ a.fmod b = a.tmod b := fun hd => by
    rw [Int.tdiv_eq_ediv_of_dvd hd, Int.fdiv_eq_ediv_of_dvd hd, Int.tmod_eq_zero_of_dvd hd,
      Int.fmod_eq_zero_of_dvd hd]
    exact ⟨rfl, rfl⟩
  by_cases c1 : a < 0 ∧ 0 < b
  · exact hdv (hd (Int.mul_neg_of_neg_of_pos c1.1 c1.2))
  by_cases c2 : 0 < a ∧ b < 0
  · exact hdv (hd (Int.mul_neg_of_pos_of_neg c2.1 c2.2))
  · exact Polars.fdiv_fmod_same c1 c2

/-- **`Profile.polars`'s binary functions are within Polars's table** (S1,
ruling 235): the reference's, but the floored `//` and `%` of integers whose
signs differ (`division_type`, `FLOOR`). -/
theorem Polars.idiv_notInt_within {x y v : Value} (hn : Polars.NotInt x ∨ Polars.NotInt y)
    (h : Profile.polars.bin .idiv x y = .ok v) : v = BinFn.apply .idiv x y := by
  rw [Polars.polars_idiv_notInt hn] at h
  cases h
  exact raiseIf_ok (Polars.ref_idiv_notInt hn)

theorem Polars.imod_notInt_within {x y v : Value} (hn : Polars.NotInt x ∨ Polars.NotInt y)
    (h : Profile.polars.bin .imod x y = .ok v) : v = BinFn.apply .imod x y := by
  rw [Polars.polars_imod_notInt hn] at h
  exact raiseIf_ok h

theorem Profile.polars_bin_within (f : BinFn) (v w x : Value) (h : Profile.polars.bin f v w = .ok x)
    (hne : f ≠ .fmod) : x = f.apply v w ∨ CallExtra Profile.polars.table (.bin f) [v, w] := by
  cases hf : f.polarsTmpl with
  | none => simp only [Profile.polars, hf] at h; exact .inl (raiseIf_ok h)
  | some t =>
    have hx := Profile.polars_bin_ok hf h
    have hfc : f = .idiv ∨ f = .imod ∨ f = .fmod ∨ f = .dmod ∨ ∃ n wr, f = .substr n wr := by
      cases f <;> simp only [BinFn.polarsTmpl, reduceCtorEq] at hf <;> simp
    rcases hfc with rfl | rfl | rfl | rfl | ⟨n, wr, rfl⟩
    rotate_left 2
    · exact absurd rfl hne
    · -- Decimal `%`: Polars floors it (D62), so it differs from the reference where `FLOOR` does.
      simp only [BinFn.polarsTmpl, Option.some.injEq] at hf; subst hf
      cases hv : v.unscaled? with
      | none =>
        rw [Profile.polars_dmod_null (.inl hv)] at h; cases h
        exact .inl (by simp only [BinFn.apply, hv])
      | some a =>
        cases hw : w.unscaled? with
        | none =>
          rw [Profile.polars_dmod_null (.inr hw)] at h; cases h
          exact .inl (by simp only [BinFn.apply, hv, hw])
        | some b =>
          by_cases hb : b = 0
          · subst hb; rw [Profile.polars_dmod_zero hv hw] at h; cases h
          · rw [Profile.polars_dmod hv hw hb] at h; cases h
            by_cases hd : floorDiffers [v, w]
            · exact .inr (callExtra_of_at (o := "division_type")
                (extraAt_of_all Profile.polars_extras (by decide)) (by simp [optionScope, hd]))
            · left
              have hd' : floorDiffers [.int a, .int b] = false := by
                have := Polars.floorDiffers_unscaled hv hw
                simp only [hd] at this
                simpa [floorDiffers] using this
              simp only [BinFn.apply, hv, hw, hb, ↓reduceIte, Polars.floorMod,
                (Polars.floor_or_differs hd').2]
    · -- `substr`: Polars's `str.slice` counts code points from 0 (`string_positions` =
      -- `ZERO_BASED_CHARS`, polars-substring), a scope that covers every call (ruling 286 B).
      have hx : extraAtB Profile.polars.table (.bin (.substr n wr)) "string_positions" = true := by
        show extraAtB Profile.polars.table (.bin (.substr none true)) "string_positions" = true
        decide
      exact .inr (callExtra_of_at hx (by simp [optionScope, positionReads]))
    · simp only [BinFn.polarsTmpl, Option.some.injEq] at hf; subst hf
      cases v
      case int a =>
        cases w
        case int b =>
          rw [Polars.floorDivT_eval] at hx; subst hx
          by_cases hb : b = 0
          · subst hb; exact .inl rfl
          by_cases hd : floorDiffers [.int a, .int b]
          · exact .inr (callExtra_of_at (o := "division_type")
              (extraAt_of_all Profile.polars_extras (by decide)) (by simp [optionScope, hd]))
          · left
            rw [(Polars.floor_or_differs (by simpa using hd)).1, Polars.apply_idiv_ne hb]
            simp [hb]
        all_goals exact .inl (Polars.idiv_notInt_within (.inr fun _ hc => by cases hc) h)
      all_goals exact .inl (Polars.idiv_notInt_within (.inl fun _ hc => by cases hc) h)
    · simp only [BinFn.polarsTmpl, Option.some.injEq] at hf; subst hf
      cases v
      case int a =>
        cases w
        case int b =>
          rw [Polars.floorModT_eval] at hx; subst hx
          by_cases hb : b = 0
          · subst hb; exact .inl rfl
          by_cases hd : floorDiffers [.int a, .int b]
          · exact .inr (callExtra_of_at (o := "division_type")
              (extraAt_of_all Profile.polars_extras (by decide)) (by simp [optionScope, hd]))
          · left
            rw [(Polars.floor_or_differs (by simpa using hd)).2, Polars.apply_imod_ne hb]
            simp [hb]
        all_goals exact .inl (Polars.imod_notInt_within (.inr fun _ hc => by cases hc) h)
      all_goals exact .inl (Polars.imod_notInt_within (.inl fun _ hc => by cases hc) h)

/-! ## Polars's lowering calls no `%` of doubles (ruling 259, R1) -/

theorem Lowering.polars_un_tmpl (f : UnFn) (en : UnEntry Profile.polars f)
    (h : Lowering.polars.un f = some en) : Functions.Ctor.bin .fmod ∉ en.tmpl.ctors := by
  -- `round(x, d)`'s entry is partial (`Polars.froundToEntry`): the zero template where it is some.
  cases f
  case froundTo d =>
    simp only [Lowering.polars, polarsOn, Substrait.polarsOn.froundTo, Polars.froundToEntry] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [UnEntry.ofAgree, Expr.ctors, Lowering.froundToTemplate, Lowering.zeroTemplate]
    · cases h
  all_goals
    simp only [Lowering.polars, polarsOn, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;>
      simp [UnEntry.native, UnEntry.ofAgree, Expr.ctors, Lowering.froundTemplate,
        Lowering.froundEvenTemplate, Lowering.fceilTemplate, Lowering.zeroTemplate, Polars.droundEntry,
        Polars.droundAwayT]

theorem Lowering.polars_bin_tmpl (f : BinFn) (en : BinEntry Profile.polars f)
    (h : Lowering.polars.bin f = some en) : Functions.Ctor.bin .fmod ∉ en.tmpl.ctors := by
  -- `substring`'s entry is partial (`Polars.substrEntry`): its templates where it is some.
  cases f
  case substr n w =>
    simp only [Lowering.polars, polarsOn, Substrait.polarsOn.substr, Polars.substrEntry] at h
    cases w <;> simp only at h <;> split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> cases n <;>
      simp [BinEntry.ofAgree, Expr.ctors, Polars.substrWrapT, Polars.substrLeftT, Polars.substrOut,
        Polars.substrRaise, Polars.sliceE, Polars.padCount]
  all_goals
    (try cases ‹BitOp›) <;>
      simp only [Lowering.polars, polarsOn, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;>
      simp [BinEntry.native, BinEntry.ofAgree, Expr.ctors, Polars.idivTemplate, Polars.imodTemplate,
        Polars.bitAndT, Polars.bitOrT, Polars.bitXorT, Polars.shlTemplate, Polars.shrTemplate,
        Polars.shlLow, Polars.shlK, Polars.shrOutside, Polars.shrPow,
        Polars.dmodTemplate, Polars.dmulEntry, Polars.dmulTemplate, Polars.dmulFits, Polars.dmulSmall,
        Polars.dmulWide, Polars.dmulQuot, Polars.dmulArg, Polars.strposEntry, Polars.strposTemplate,
        Lowering.splitFirstSchemaT, Lowering.splitGuard]

/-- **Polars's lowering calls no `%` of doubles** (R1): the table has no entry
for it (`refusing`), and no template calls it, so no expression of a plan it
lowers does. -/
theorem Lowering.polars_no_fmod {r r' : Rel} (hr : Lowering.polars.lowerRel? r = .ok r') :
    ∀ e ∈ r'.mappedExprs, Functions.Ctor.bin .fmod ∉ e.ctors := fun e' he' => by
  obtain ⟨e, t, ht, rfl⟩ := Lowering.mem_lowerRel? hr he'
  exact Lowering.lower_not_mem_ctors (Lowering.polars_un_tmpl) (Lowering.polars_bin_tmpl) ht

-- Ruling 290's P4: no entry, of one argument or two, calls Polars's `%` of doubles
-- (`Lowering.polars_no_fmod` proves it for every lowered plan).
#guard letI := Boxes.Ambient.none
  ((LoweringExport.unFns ++ [0, 2, 22].map UnFn.froundTo ++ (List.range 6).map UnFn.dround).all
      fun f => (Lowering.polars.un f).all fun e => !e.tmpl.ctors.contains (Functions.Ctor.bin .fmod)) &&
    LoweringExport.binFns.all fun f => (Lowering.polars.bin f).all fun e =>
      !e.tmpl.ctors.contains (Functions.Ctor.bin .fmod)

-- Ruling 282's T1: Polars's Int128 `*` (`dmul`) is exact below `2¹²⁷` only, and no
-- template of the table calls it but `dmul`'s own, whose bound is proved
-- (`Polars.dmul_bound`).
#guard letI := Boxes.Ambient.none
  (LoweringExport.unFns.all fun f => (Lowering.polars.un f).all fun e =>
    !e.tmpl.ctors.contains (Functions.Ctor.bin .dmul)) &&
  LoweringExport.binFns.all fun f => f == .dmul || (Lowering.polars.bin f).all fun e =>
    !e.tmpl.ctors.contains (Functions.Ctor.bin .dmul)

omit [Boxes.Ambient] in
/-- The same for the decimal casts' entry, whose parameter the check above
cannot list (`Polars.droundEntry`). -/
example (k : Nat) : Functions.Ctor.bin .dmul ∉ (Polars.droundAwayT k).ctors := by
  simp [Polars.droundAwayT, Expr.ctors]

-- Ruling 290's P4: Polars's `str.find` (native `strpos`) is called by no entry, and its
-- split only by the split's entry and `strpos`'s template, each behind
-- `Lowering.splitGuard` (`Polars.split_native_not_excepted`).
#guard letI := Boxes.Ambient.none
  (LoweringExport.unFns.all fun f => (Lowering.polars.un f).all fun e =>
    !e.tmpl.ctors.contains (Functions.Ctor.bin .strpos) &&
      !e.tmpl.ctors.contains (Functions.Ctor.bin .splitFirst)) &&
  LoweringExport.binFns.all fun f => (Lowering.polars.bin f).all fun e =>
    !e.tmpl.ctors.contains (Functions.Ctor.bin .strpos) &&
      (f == .splitFirst || f == .strpos || !e.tmpl.ctors.contains (Functions.Ctor.bin .splitFirst))

/-- **`Polars.impl` is within Polars's table**: where the profile gives a
value, the profile's (`Profile.polars_un_within`, `Profile.polars_bin_within`),
and Polars's own elsewhere (`Polars.errBin_within`). -/
theorem Polars.impl_within : Polars.impl.Within Profile.polars.table := by
  refine ⟨fun f v => ?_, fun f v w => ?_⟩
  · show (match Profile.polars.un f v with | .ok w => w | .error _ => UnFn.apply f v) = _ ∨ _
    cases hu : Profile.polars.un f v with
    | ok w => exact Profile.polars_un_within f v w hu
    | error _ => exact .inl rfl
  · by_cases hx : f ∈ Polars.implExceptions
    · exact .inl (by simp [Polars.impl, hx])
    simp only [Polars.impl, hx, ↓reduceIte]
    show (match Profile.polars.bin f v w with | .ok x => x | .error _ => Polars.errBin f v w) = _ ∨ _
    cases hb : Profile.polars.bin f v w with
    | ok x => exact Profile.polars_bin_within f v w x hb (by simpa [Polars.implExceptions] using hx)
    | error _ => exact Polars.errBin_within f v w

/-- **A plan Polars's table lowers runs correctly on Polars, or raises**
(ruling 277's second branch, 256 B; for Polars ruling 282): with every guard
kept, the lowered plan gives `Rel.eval`'s rows wherever it does not raise
under Polars's profile, where `Polars.impl` is the profile's
(`Expr.evalOkOr_of_evalP`) and the lowering exact (`Lowering.lowerRel?_sound`).
A raise is a template's own guard (a one-sided entry's, as `dmul`'s), which
the translation checks: no guarantee rests on Polars raising (D70). -/
theorem Rel.polars_sound_or_raises {cat : Catalog} {r r' : Rel}
    (hr : Lowering.polars.lowerRel? r = .ok r') (h1 : ¬r'.Raises Profile.polars cat) :
    r'.eval cat Polars.impl = r.eval cat := by
  have hI : ∀ {e : Expr} {row : Row} {v : Value}, Functions.Ctor.bin .fmod ∉ e.ctors →
      e.evalP Profile.polars row = .ok v → e.eval row Polars.impl = v := fun he hv => by
    rw [Expr.evalI_congr (Polars.impl_agreeOn fun f hf => by
      simp only [Polars.implExceptions, List.mem_singleton] at hf; subst hf; exact he)]
    exact Expr.evalOkOr_of_evalP hv
  rw [Rel.eval_congr_ok_on (Q := fun e => Functions.Ctor.bin .fmod ∉ e.ctors) hI
    (Lowering.polars_no_fmod hr) h1]
  exact Lowering.lowerRel?_sound Lowering.polars_noneOnDbl hr h1

/-- The bounds of an abstract value of integers and decimals only (an integer's own, a
decimal's unscaled one), where both are finite. A value that may be NULL is left out: the
contracts ruling 296 serves read columns declared NOT NULL, and the template's NULL case
stays on the guarded branch. -/
def Polars.decBound? (a : AVal) : Option (Int × Int) :=
  if a.null || a.str || a.tt || a.ff || a.list || a.struct then none
  else match a.nk, a.int with
    | some .int, some ⟨some l, some h⟩ | some (.dec _), some ⟨some l, some h⟩ => some (l, h)
    | _, _ => none

/-- **Where `Polars.dmulEntry` cannot raise** (ruling 296): a decimal product whose operands'
descriptions bound `|i · j|` by `2¹²⁶ - 1`, where the template's guard holds. -/
def Polars.dmulSafe : BinFn → AVal → AVal → Bool
  | .dmul, a, b => match decBound? a, decBound? b with
    | some (l₁, h₁), some (l₂, h₂) =>
      decide (max l₁.natAbs h₁.natAbs * max l₂.natAbs h₂.natAbs ≤ 2 ^ 126 - 1)
    | _, _ => false
  | _, _, _ => false

omit [Boxes.Ambient] in
/-- A value `decBound?` describes is an integer or a decimal whose unscaled integer lies within
the bounds. -/
theorem Polars.decBound_mem {a : AVal} {l h : Int} (hb : Polars.decBound? a = some (l, h))
    {x : Value} (hx : a.Mem x) : ∃ i, x.unscaled? = some i ∧ l ≤ i ∧ i ≤ h := by
  unfold Polars.decBound? at hb
  split at hb
  · cases hb
  rename_i hf
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, ht⟩, hff⟩, hl⟩, hst⟩ := hf
  split at hb <;> (try cases hb) <;> rename_i hnk hint <;>
    cases x <;> simp_all [AVal.Mem, AVal.MemNum, Bound.Mem, NumKind.norm]

/-- **`Polars.dmulSafe` is sound** (ruling 296): where it accepts the operands' descriptions,
the product of their unscaled integers is within `2¹²⁶ - 1`, where Polars's template is the
reference's product (`Polars.dmul_agree_of_bound`). -/
theorem Polars.dmulSafe_agrees : Lowering.polars.SafeAgrees Polars.dmulSafe := by
  intro f en ea eb x y hen hs hx hy _
  cases f <;> simp only [Polars.dmulSafe, Bool.false_eq_true] at hs
  simp only [Lowering.polars, polarsOn, Option.some.injEq] at hen
  subst hen
  split at hs
  · rename_i l₁ h₁ l₂ h₂ hb₁ hb₂
    obtain ⟨i, hi, hli, hih⟩ := Polars.decBound_mem hb₁ hx
    obtain ⟨j, hj, hlj, hjh⟩ := Polars.decBound_mem hb₂ hy
    have hM := of_decide_eq_true hs
    have hai : i.natAbs ≤ max l₁.natAbs h₁.natAbs := by omega
    have haj : j.natAbs ≤ max l₂.natAbs h₂.natAbs := by omega
    have hp : (i * j).natAbs ≤ 2 ^ 126 - 1 := by
      rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hai haj) hM
    refine Polars.dmul_agree_of_bound hi hj ?_
    generalize i * j = m at hp
    omega
  · cases hs

/-- **A verified plan runs on Polars, guards dropped** (ruling 277's first
branch, 256 A). When `Rel.mayIssues` reports nothing but assumed issues
(whose guards the translation keeps), on every catalog that satisfies the
preconditions, a plan whose expressions Polars's table lowers exactly
(`Rel.ExactOnB`, false where it multiplies decimals: `dmul`'s entry is
one-sided) gives `Rel.eval`'s rows lowered, run with Polars's functions and
without its other guards. The reference raises nowhere
(`Rel.not_raises_of_assumed`), so the lowered plan raises nowhere under
Polars's profile (`Lowering.lowerRel?_raises`), and
`Rel.polars_sound_or_raises` gives the rows. -/
theorem Rel.polars_sound {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {T : WindowKeys} (hT : T.SoundAll cat)
    {r r' : Rel} (hr : Lowering.polars.lowerRel? r = .ok r') (hwf : r.WF cat)
    (hsmall : r.Small cat) (hs : r.looseSub = true)
    (hm : (r.mayIssues cat A F T false).all (·.1.assumed) = true)
    (hx : r.ExactOnB Lowering.polars = true ∨
      r.ExactOnAB Lowering.polars Polars.dmulSafe cat A F T = true) :
    r'.eval cat Polars.impl = r.eval cat := by
  have h0 := Rel.not_raises_of_assumed hcat hA hF hT hwf hsmall hs hm
  refine Rel.polars_sound_or_raises hr fun h => h0 ?_
  rcases hx with hx | hx
  · exact Lowering.lowerRel?_raises Lowering.polars_noneOnDbl (Rel.exactOn_of_exactOnB hx) hr h
  · exact Lowering.lowerRel?_raises_bounds Lowering.polars_noneOnDbl Polars.dmulSafe_agrees hcat
      hA hF hT hwf hx hr h

/-- Polars: the plan lowered by `Lowering.polars`, run with `Polars.impl`. -/
def Engine.polars : Engine where
  name := "polars"
  profile := Profile.polars
  table := Profile.polars.table
  obs := Profile.polars.obs
  lower r := (Lowering.polars.lowerRel? r).toOption
  impl := Polars.impl
  within := Polars.impl_within

theorem Engine.polars_lower {r r' : Rel} (h : Engine.polars.lower r = some r') :
    Lowering.polars.lowerRel? r = .ok r' := by
  simp only [Engine.polars] at h
  cases hr : Lowering.polars.lowerRel? r <;> simp_all [Except.toOption]

/-- **Polars's side condition** (ruling 277's form, `Engine.ExactOrNoRaiseSide`, widened by
ruling 296): the run is guard-free and the plan is lowered exactly, by exact entries
(`Rel.ExactOnB`) or where the decimal products' operands are bounded by the inputs'
descriptions (`Rel.ExactOnAB` with `Polars.dmulSafe`), or the lowered plan, every guard
kept, does not raise. -/
def Engine.PolarsSide (cat : Catalog) (r : Rel) : Prop :=
  (∃ A F T, Engine.GuardFreeData cat A F T r ∧ Engine.GuardFreePlan cat A F T r ∧
    (r.ExactOnB Lowering.polars = true ∨
      r.ExactOnAB Lowering.polars Polars.dmulSafe cat A F T = true)) ∨
    Engine.polars.NoRaiseSide cat r

/-- `Engine.ExactOrNoRaiseSide` is Polars's side condition: the side only widens
(ruling 296). -/
theorem Engine.polarsSide_of {cat : Catalog} {r : Rel}
    (h : Engine.polars.ExactOrNoRaiseSide Lowering.polars cat r) : Engine.PolarsSide cat r := by
  rcases h with ⟨hx, A, F, T, hd, hp⟩ | hn
  · exact .inl ⟨A, F, T, hd, hp, .inl hx⟩
  · exact .inr hn

/-- **Polars's run is sound** under `Engine.PolarsSide`: `Rel.polars_sound` on
the first branch, `Rel.polars_sound_or_raises` on the second. -/
theorem Engine.polars_sound : Engine.polars.Sound Engine.PolarsSide := by
  intro cat r r' hl hb
  have hr := Engine.polars_lower hl
  show r.Allowed cat (r'.eval cat Polars.impl)
  rcases hb with ⟨_, _, _, ⟨hcat, hA, hF, hT, hsmall⟩, ⟨hwf, hs, hm⟩, hx⟩ | hn
  · rw [Rel.polars_sound hcat hA hF hT hr hwf hsmall hs hm hx]; exact r.eval_allowed cat
  · rw [Rel.polars_sound_or_raises hr (hn r' hl)]; exact r.eval_allowed cat

end Substrait

namespace Substrait
section Example
attribute [local instance] Engine.exampleBoxes

/-- Polars on the example of `Sound.lean`: `Engine.contract_sound`'s hypotheses
hold (`Engine.example_contract`), so the postcondition holds on the rows
Polars's functions compute. -/
theorem Engine.polars_contract_example :
    ∀ row ∈ postRows Engine.examplePost [2]
        (Engine.examplePlan.eval Engine.exampleCat Engine.polars.impl),
      ∀ v ∈ row, v = .bool true := by
  exact Engine.example_contract Engine.polars_sound (T' := Engine.examplePlan) rfl
    (Engine.polarsSide_of (.inl ⟨rfl, Engine.guardFreeSide_example⟩))

end Example

-- Every function the generated lowering writes natively reads the reference's
-- behaviour from the table at each of its options (`nativeOffReference`, ruling
-- 278's addendum), but at the pending functions and options listed. Ruling 282 (F282)
-- accepts the list: it only shrinks (the guard fails on a new entry and on a fixed
-- one), and a pending function stays on the hand-written translation path until
-- its entry is resolved. The check reads options per function (C1) and skips those
-- the observation row absorbs (C2, C3); what is left is ruling 282's C4, likely real.
#guard letI := Boxes.Ambient.none
  nativeOffIs Profile.polars.table Profile.polars.obs Lowering.polars.nativeUn Lowering.polars.nativeBin
    -- `substring` is `Polars.substrEntry` over Polars's zero-based `str.slice` (ruling 286 B).
    []
    -- C7: `+` and `-` of decimals are at `max(s₁, s₂)` on Polars and never rescale.
    [(.bin .dadd, "decimal_rescale", "polars-decimal-arith"),
     (.bin .dsub, "decimal_rescale", "polars-decimal-arith")]
    -- C8: `round(x, d)` asks for half away from zero (`Polars.asks`).
    Polars.asks

-- Ruling 290's P4: Polars's slice is called only by `Polars.substrEntry`'s templates, which
-- raise before it for an offset out of range (`Polars.substr_native_not_excepted`). No other
-- entry, of one argument or two, calls it.
#guard letI := Boxes.Ambient.none
  let isSlice : Functions.Ctor → Bool := fun | .bin (.substr _ _) => true | _ => false
  ((LoweringExport.unFns ++ [0, 2, 22].map UnFn.froundTo ++ (List.range 6).map UnFn.dround).all fun f =>
      (Lowering.polars.un f).all fun e => !e.tmpl.ctors.any isSlice) &&
    LoweringExport.binFns.all fun f => (Lowering.polars.bin f).all fun e => !e.tmpl.ctors.any isSlice

/-! ## Within an open class, as a relation (ruling 300)

Polars's zero of a sum, difference or power of doubles is no function of the inputs: its
literal kernels compute `x + 0.0` as `x` and `0.0 - x` as `-x` in a morsel of two rows or
more and IEEE's sum in a morsel of one (polars-zero-sign-streaming, polars-zero-add), and
`x ** 0.5` as `sqrt(x)`. So the row is a relation (ruling 298's W1, as amended by ruling
300): Polars's result is in the class of `Profile.polars`'s IEEE result, which states IEEE's
member. The reference's zero is the class (D47 rule 1, as amended), so the rows that say so
are native, as DuckDB's and Spark's are; `fp.arith`'s, whose member the morsels pick, is
rerun up to `canon`, and `power`'s is a function of its inputs. -/

/-- **Polars's own `+`, `-` and `power` of doubles**: a result `r` within the class of
`Profile.polars`'s, which no function of the inputs picks (W1, as amended). Trusted, from the
facts. -/
def Polars.arithOwn [Boxes.Ambient] (f : BinFn) (v w r : Value) : Prop :=
  r.canonV = ((Profile.polars.bin f v w).toOption.getD r).canonV

/-- The groups whose `zero_sign` Polars's member leaves open: `+`, `-` (`fp.arith`) and
`power` (`fp.pow`, read from the option-wide row). -/
def Polars.arithOwnGroups : List (Option String) := [some "fp.arith", none]

-- Each row is native with no shim and names its facts; `fp.arith`'s reruns are up to `canon`.
#guard Polars.arithOwnGroups.all fun g =>
  Profile.polars.obs.any fun (g', o, r) =>
    g' == g && o == "zero_sign" && r.cls == .refines && r.evidence != .none &&
      r.shim.isNone && (g != some "fp.arith" || r.rerun == some { zeros := .canon })

end Substrait
