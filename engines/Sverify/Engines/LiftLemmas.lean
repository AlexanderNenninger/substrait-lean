import Sverify.Core.Profile

/-!
# Lemmas the generated lift proofs compute with (#866)

What the reference gives for the functions a SQL lift reads, `BinFn.apply` one
equation per function, and the special double codes' cases: the simp sets of
every surface's lift proofs (`engines/Sverify/Engines/LiftSearch.lean`) rewrite
with these, so `simp` never unfolds `BinFn.apply` or `Profile.reference` to
get them. An engine's own profile has its lemmas in its package
(`DuckDBSQL.duck_*`).
-/

namespace Substrait

variable [Boxes.Ambient]

omit [Boxes.Ambient] in
theorem FloatCode.ofInt_ne_posInf (i : Int) : FloatCode.ofInt i ≠ FloatCode.posInf := by
  have := FloatCode.ofInt_bounds i; omega

omit [Boxes.Ambient] in
theorem FloatCode.ofInt_ne_negInf (i : Int) : FloatCode.ofInt i ≠ FloatCode.negInf := by
  have := FloatCode.ofInt_bounds i; omega

/-- `BinFn.apply` on two doubles, one equation per function: the proofs below
rewrite with these, so `simp` never unfolds `BinFn.apply` (and builds its
match splitter) to get them. -/
theorem LiftLemmas.apply_fadd_float (a b : Int) :
    BinFn.apply .fadd (.float a) (.float b) = .float (FloatCode.fadd a b) := rfl

theorem LiftLemmas.apply_fsub_float (a b : Int) :
    BinFn.apply .fsub (.float a) (.float b) = .float (FloatCode.fsub a b) := rfl

theorem LiftLemmas.apply_fmul_float (a b : Int) :
    BinFn.apply .fmul (.float a) (.float b) = .float (FloatCode.fmul a b) := rfl

theorem LiftLemmas.apply_fdiv_float (a b : Int) :
    BinFn.apply .fdiv (.float a) (.float b) = .float (FloatCode.fdiv a (FloatCode.canon b)) := rfl

theorem LiftLemmas.apply_fdivIeee_float (a b : Int) :
    BinFn.apply .fdivIeee (.float a) (.float b) = .float (FloatCode.fdiv a b) := rfl

theorem LiftLemmas.apply_fmod_float (a b : Int) :
    BinFn.apply .fmod (.float a) (.float b) = .float (FloatCode.fmod a b) := rfl

theorem LiftLemmas.apply_fpow_float (a b : Int) :
    BinFn.apply .fpow (.float a) (.float b) = .float (FloatCode.lift₂ Float.pow a b) := rfl

theorem LiftLemmas.ref_itof (i : Int) :
    Profile.reference.un .itof (.int i) = .ok (.float (FloatCode.ofInt i)) := rfl

theorem LiftLemmas.ref_fmath_float (f : FMath) (c : Int) :
    Profile.reference.un (.fmath f) (.float c) =
      match f.apply c with | some r => .ok (.float r) | none => .error .domain := by
  cases h : f.apply c <;>
    simp [Profile.reference, raiseIf, UnFn.issue, UnFn.apply, domainIssue, h, Issue.isError]

theorem LiftLemmas.ref_fmath_null (f : FMath) : Profile.reference.un (.fmath f) .null = .ok .null := rfl

theorem LiftLemmas.ref_itof_null : Profile.reference.un .itof .null = .ok .null := rfl

/-- D52's source mark is the identity and raises nothing. -/
theorem LiftLemmas.ref_approx (k : Nat) (v : Value) : Profile.reference.un (.approx k) v = .ok v := by
  cases v <;> rfl

omit [Boxes.Ambient] in
theorem FloatCode.ofInt_ne_nan (i : Int) : FloatCode.ofInt i ≠ FloatCode.nan := by
  have := FloatCode.ofInt_bounds i; have := FloatCode.posInf_lt_nan; omega

omit [Boxes.Ambient] in
/-- Division of or by either NaN code is the NaN. -/
theorem LiftLemmas.fdiv_nan_r (a : Int) : FloatCode.fdiv a FloatCode.nan = FloatCode.nan := by
  simp only [FloatCode.fdiv, FloatCode.divI, FloatCode.isNanCode_nans, Bool.or_true, ite_true]

omit [Boxes.Ambient] in
theorem LiftLemmas.fdiv_negNan_r (a : Int) : FloatCode.fdiv a FloatCode.negNan = FloatCode.nan := by
  simp only [FloatCode.fdiv, FloatCode.divI, FloatCode.isNanCode_nans, Bool.or_true, ite_true]

omit [Boxes.Ambient] in
theorem LiftLemmas.fdiv_nan_l (b : Int) : FloatCode.fdiv FloatCode.nan b = FloatCode.nan := by
  simp only [FloatCode.fdiv, FloatCode.divI, FloatCode.isNanCode_nans, Bool.true_or, ite_true]

omit [Boxes.Ambient] in
theorem LiftLemmas.fdiv_negNan_l (b : Int) : FloatCode.fdiv FloatCode.negNan b = FloatCode.nan := by
  simp only [FloatCode.fdiv, FloatCode.divI, FloatCode.isNanCode_nans, Bool.true_or, ite_true]

theorem LiftLemmas.ref_fdiv_float (a b : Int) :
    Profile.reference.bin .fdiv (.float a) (.float b) =
      if FloatCode.canon b = 0 then .error .divByZero else if nanCase .fdiv a b then .error .domain
      else .ok (.float (FloatCode.fdiv a (FloatCode.canon b))) := by
  by_cases hb : FloatCode.canon b = 0 <;> by_cases hn : nanCase .fdiv a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fdiv_float, hb, hn, Issue.isError]

theorem LiftLemmas.ref_fmod_float (a b : Int) :
    Profile.reference.bin .fmod (.float a) (.float b) =
      if FloatCode.canon b = 0 then .error .divByZero else if nanCase .fmod a b then .error .domain
      else .ok (.float (FloatCode.fmod a b)) := by
  by_cases hb : FloatCode.canon b = 0 <;> by_cases hn : nanCase .fmod a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fmod_float, hb, hn, Issue.isError]

theorem LiftLemmas.ref_fdiv_null_l (y : Value) : Profile.reference.bin .fdiv .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fdiv_null_r (x : Value) : Profile.reference.bin .fdiv x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_fmod_null_l (y : Value) : Profile.reference.bin .fmod .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fmod_null_r (x : Value) : Profile.reference.bin .fmod x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_fadd_float (a b : Int) :
    Profile.reference.bin .fadd (.float a) (.float b) =
      if nanCase .fadd a b then .error .domain else .ok (.float (FloatCode.fadd a b)) := by
  by_cases hn : nanCase .fadd a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fadd_float, hn, Issue.isError]

theorem LiftLemmas.ref_fadd_null_l (y : Value) : Profile.reference.bin .fadd .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fadd_null_r (x : Value) : Profile.reference.bin .fadd x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_fsub_float (a b : Int) :
    Profile.reference.bin .fsub (.float a) (.float b) =
      if nanCase .fsub a b then .error .domain else .ok (.float (FloatCode.fsub a b)) := by
  by_cases hn : nanCase .fsub a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fsub_float, hn, Issue.isError]

theorem LiftLemmas.ref_fsub_null_l (y : Value) : Profile.reference.bin .fsub .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fsub_null_r (x : Value) : Profile.reference.bin .fsub x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_fmul_float (a b : Int) :
    Profile.reference.bin .fmul (.float a) (.float b) =
      if nanCase .fmul a b then .error .domain else .ok (.float (FloatCode.fmul a b)) := by
  by_cases hn : nanCase .fmul a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fmul_float, hn, Issue.isError]

theorem LiftLemmas.ref_fmul_null_l (y : Value) : Profile.reference.bin .fmul .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fmul_null_r (x : Value) : Profile.reference.bin .fmul x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_fpow_null_l (y : Value) : Profile.reference.bin .fpow .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fpow_null_r (x : Value) : Profile.reference.bin .fpow x .null = .ok .null := by
  cases x <;> rfl

theorem LiftLemmas.ref_ffloor_float (c : Int) :
    Profile.reference.un .ffloor (.float c) = .ok (.float (FloatCode.floor c)) := rfl

theorem LiftLemmas.ref_ffloor_null : Profile.reference.un .ffloor .null = .ok .null := rfl

theorem LiftLemmas.apply_eq_int (a b : Int) : BinFn.apply .eq (.int a) (.int b) = .bool (decide (a = b)) := rfl

theorem LiftLemmas.apply_lt_int (a b : Int) : BinFn.apply .lt (.int a) (.int b) = .bool (decide (a < b)) := rfl

theorem LiftLemmas.apply_eq_float (a b : Int) :
    BinFn.apply .eq (.float a) (.float b) =
      .bool (decide (FloatCode.canon a = FloatCode.canon b)) := by
  simp only [BinFn.apply]; rfl

theorem LiftLemmas.apply_lt_float (a b : Int) :
    BinFn.apply .lt (.float a) (.float b) =
      .bool (decide (FloatCode.canon a < FloatCode.canon b)) := by
  simp only [BinFn.apply]

theorem LiftLemmas.apply_eq_null_l (y : Value) : BinFn.apply .eq .null y = .null := by cases y <;> rfl

theorem LiftLemmas.apply_eq_null_r (x : Value) : BinFn.apply .eq x .null = .null := by cases x <;> rfl

theorem LiftLemmas.apply_lt_null_l (y : Value) : BinFn.apply .lt .null y = .null := by cases y <;> rfl

theorem LiftLemmas.apply_lt_null_r (x : Value) : BinFn.apply .lt x .null = .null := by cases x <;> rfl

omit [Boxes.Ambient] in
theorem LiftLemmas.canon_nan : FloatCode.canon FloatCode.nan = FloatCode.nan :=
  FloatCode.canon_of_isRef FloatCode.isRef_nan

omit [Boxes.Ambient] in
theorem LiftLemmas.canon_one : FloatCode.canon FloatCode.one = FloatCode.one :=
  FloatCode.canon_of_bounds ⟨by have := FloatCode.negInf_lt_zero; have := FloatCode.zero_lt_one; omega,
    FloatCode.one_lt_posInf⟩

omit [Boxes.Ambient] in
theorem LiftLemmas.canon_negOne : FloatCode.canon FloatCode.negOne = FloatCode.negOne :=
  FloatCode.canon_of_bounds ⟨by
    have := FloatCode.one_lt_posInf; have := FloatCode.zero_lt_one; have := FloatCode.negInf_eq
    have := FloatCode.posInf_eq; show _ < -FloatCode.one; omega,
    by have := FloatCode.zero_lt_one; have := FloatCode.zero_lt_posInf; show -FloatCode.one < _; omega⟩

omit [Boxes.Ambient] in
theorem LiftLemmas.negOne_eq : FloatCode.negOne = -FloatCode.one := rfl

omit [Boxes.Ambient] in
/-- A double of `DuckType.double`'s range is canonical. -/
theorem LiftLemmas.canon_of_has {c : Int}
    (h : (FloatCode.negInf ≤ c ∧ c ≤ FloatCode.posInf) ∨ c = FloatCode.nan) : FloatCode.canon c = c :=
  FloatCode.canon_of_isRef (by
    rcases h with ⟨h1, h2⟩ | rfl
    · exact ⟨h1, Int.le_trans h2 (Int.le_of_lt FloatCode.posInf_lt_nan)⟩
    · exact FloatCode.isRef_nan)

omit [Boxes.Ambient] in
/-- The floor of a canonical double is canonical (`power`'s guard reads it). -/
theorem LiftLemmas.canon_floor_of_has {c : Int}
    (h : (FloatCode.negInf ≤ c ∧ c ≤ FloatCode.posInf) ∨ c = FloatCode.nan) :
    FloatCode.canon (FloatCode.floor c) = FloatCode.floor c :=
  FloatCode.canon_floor (LiftLemmas.canon_of_has h)

omit [Boxes.Ambient] in
theorem LiftLemmas.canon_negZero : FloatCode.canon FloatCode.negZero = 0 := fp64.canon_negZero

omit [Boxes.Ambient] in
theorem LiftLemmas.canon_negNan : FloatCode.canon FloatCode.negNan = FloatCode.nan := fp64.canon_negNan

omit [Boxes.Ambient] in
theorem LiftLemmas.nan_eq : FloatCode.nan = 2 * (FloatCode.maxMag : Int) + 5 := fp64.nan_eq

/-- The special codes' values, for `omega`: `decide` would compare their
huge numerals. -/
local macro "codes_omega" : tactic => `(tactic| (
  have := FloatCode.negZero_eq'; have := FloatCode.negNan_eq'; have := FloatCode.negInf_eq
  have := FloatCode.posInf_eq; have := LiftLemmas.nan_eq; have := FloatCode.zero_lt_one
  have := FloatCode.one_lt_posInf; have := LiftLemmas.negOne_eq
  omega))

omit [Boxes.Ambient] in
/-- The special codes against the other constants, for the lift's proofs:
`decide` would compare their huge numerals. -/
theorem LiftLemmas.zero_ne_negZero : ¬ ((0 : Int) = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_zero : ¬ (FloatCode.negZero = (0 : Int)) := fun h => LiftLemmas.zero_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.zero_ne_negNan : ¬ ((0 : Int) = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_zero : ¬ (FloatCode.negNan = (0 : Int)) := fun h => LiftLemmas.zero_ne_negNan h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.posInf_ne_negZero : ¬ (FloatCode.posInf = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_posInf : ¬ (FloatCode.negZero = FloatCode.posInf) := fun h => LiftLemmas.posInf_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.posInf_ne_negNan : ¬ (FloatCode.posInf = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_posInf : ¬ (FloatCode.negNan = FloatCode.posInf) := fun h => LiftLemmas.posInf_ne_negNan h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.negInf_ne_negZero : ¬ (FloatCode.negInf = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_negInf : ¬ (FloatCode.negZero = FloatCode.negInf) := fun h => LiftLemmas.negInf_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.negInf_ne_negNan : ¬ (FloatCode.negInf = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_negInf : ¬ (FloatCode.negNan = FloatCode.negInf) := fun h => LiftLemmas.negInf_ne_negNan h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.nan_ne_negZero : ¬ (FloatCode.nan = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_nan : ¬ (FloatCode.negZero = FloatCode.nan) := fun h => LiftLemmas.nan_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.nan_ne_negNan : ¬ (FloatCode.nan = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_nan : ¬ (FloatCode.negNan = FloatCode.nan) := fun h => LiftLemmas.nan_ne_negNan h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.one_ne_negZero : ¬ (FloatCode.one = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_one : ¬ (FloatCode.negZero = FloatCode.one) := fun h => LiftLemmas.one_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.one_ne_negNan : ¬ (FloatCode.one = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_one : ¬ (FloatCode.negNan = FloatCode.one) := fun h => LiftLemmas.one_ne_negNan h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.negOne_ne_negZero : ¬ (FloatCode.negOne = FloatCode.negZero) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negZero_ne_negOne : ¬ (FloatCode.negZero = FloatCode.negOne) := fun h => LiftLemmas.negOne_ne_negZero h.symm

omit [Boxes.Ambient] in
theorem LiftLemmas.negOne_ne_negNan : ¬ (FloatCode.negOne = FloatCode.negNan) := by codes_omega

omit [Boxes.Ambient] in
theorem LiftLemmas.negNan_ne_negOne : ¬ (FloatCode.negNan = FloatCode.negOne) := fun h => LiftLemmas.negOne_ne_negNan h.symm

omit [Boxes.Ambient] in
/-- The two codes of zero. -/
theorem LiftLemmas.canon_eq_zero_iff (c : Int) :
    FloatCode.canon c = 0 ↔ c = 0 ∨ c = FloatCode.negZero := by
  have := FloatCode.negZero_eq'; have := FloatCode.negNan_eq'; have := LiftLemmas.nan_eq
  have e0 : fp64.negZero = FloatCode.negZero := rfl
  have e1 : fp64.negNan = FloatCode.negNan := rfl
  have e2 : fp64.nan = FloatCode.nan := rfl
  simp only [FloatCode.canon, FloatFormat.canon, e0, e1, e2]
  split <;> (try split) <;> omega

omit [Boxes.Ambient] in
/-- The two codes of NaN. -/
theorem LiftLemmas.canon_eq_nan_iff (c : Int) :
    FloatCode.canon c = FloatCode.nan ↔ c = FloatCode.nan ∨ c = FloatCode.negNan := by
  have := FloatCode.negZero_eq'; have := FloatCode.negNan_eq'; have := LiftLemmas.nan_eq
  have e0 : fp64.negZero = FloatCode.negZero := rfl
  have e1 : fp64.negNan = FloatCode.negNan := rfl
  have e2 : fp64.nan = FloatCode.nan := rfl
  simp only [FloatCode.canon, FloatFormat.canon, e0, e1, e2]
  split <;> (try split) <;> omega

omit [Boxes.Ambient] in
theorem LiftLemmas.ofInt_zero : FloatCode.ofInt 0 = 0 := by
  rw [FloatCode.ofInt_exact (by decide)]; simp [FloatCode.exactCode, FloatFormat.exactCode]

omit [Boxes.Ambient] in
/-- An integer's double has the integer's sign. -/
theorem LiftLemmas.ofInt_pos (i : Int) : (0 < FloatCode.ofInt i) = (0 < i) := by
  have h0 := LiftLemmas.ofInt_zero
  apply propext; constructor
  · intro h
    if hi : 0 < i then exact hi
    else have := FloatCode.ofInt_mono (show i ≤ 0 by omega); omega
  · intro h
    have := FloatCode.ofInt_mono (show 0 ≤ i by omega)
    have := FloatCode.ofInt_ne_zero (show i ≠ 0 by omega); omega

omit [Boxes.Ambient] in
theorem LiftLemmas.ofInt_eq_zero (i : Int) : (FloatCode.ofInt i = 0) = (i = 0) := by
  apply propext; constructor
  · intro h
    if hi : i = 0 then exact hi else exact absurd h (FloatCode.ofInt_ne_zero hi)
  · rintro rfl; exact LiftLemmas.ofInt_zero

/-- IEEE division raises where `/` does (D76): by a zero, then at `/`'s NaN case. -/
theorem LiftLemmas.ref_fdivIeee_float (a b : Int) :
    Profile.reference.bin .fdivIeee (.float a) (.float b) =
      if FloatCode.canon b = 0 then .error .divByZero
      else if nanCase .fdiv a b then .error .domain else .ok (.float (FloatCode.fdiv a b)) := by
  by_cases hz : FloatCode.canon b = 0 <;> by_cases hn : nanCase .fdiv a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fdivIeee_float, hz, hn,
      Issue.isError]

theorem LiftLemmas.ref_fdivIeee_null_l (y : Value) : Profile.reference.bin .fdivIeee .null y = .ok .null := by
  cases y <;> rfl

theorem LiftLemmas.ref_fdivIeee_null_r (x : Value) : Profile.reference.bin .fdivIeee x .null = .ok .null := by
  cases x <;> rfl

omit [Boxes.Ambient] in
theorem LiftLemmas.ite_or {α} {p q : Prop} [Decidable p] [Decidable q] (a b : α) :
    (if p ∨ q then a else b) = if p then a else if q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem LiftLemmas.ref_ftoi_null : Profile.reference.un .ftoi .null = .ok .null := rfl

theorem LiftLemmas.ref_fround_float (c : Int) :
    Profile.reference.un .fround (.float c) = .ok (.float (FloatCode.ieeeZero c (FloatCode.round c))) := by
  simp only [Profile.reference, UnFn.issue, UnFn.apply, raiseIf]

theorem LiftLemmas.ref_fround_null : Profile.reference.un .fround .null = .ok .null := rfl

theorem LiftLemmas.ref_froundEven_float (c : Int) :
    Profile.reference.un .froundEven (.float c) = .ok (.float (FloatCode.ieeeZero c (FloatCode.roundEven c))) := by
  simp only [Profile.reference, UnFn.issue, UnFn.apply, raiseIf]

theorem LiftLemmas.ref_froundEven_null : Profile.reference.un .froundEven .null = .ok .null := rfl

theorem LiftLemmas.ref_fceil_float (c : Int) :
    Profile.reference.un .fceil (.float c) = .ok (.float (FloatCode.ieeeZero c (FloatCode.ceil c))) := by
  simp only [Profile.reference, UnFn.issue, UnFn.apply, raiseIf]

theorem LiftLemmas.ref_fceil_null : Profile.reference.un .fceil .null = .ok .null := rfl

theorem LiftLemmas.ref_fpow_float (a b : Int) :
    Profile.reference.bin .fpow (.float a) (.float b) =
      if negInfPow a b || nanCase .fpow a b then .error .domain
      else .ok (.float (FloatCode.lift₂ Float.pow a b)) := by
  by_cases hi : negInfPow a b <;> by_cases hn : nanCase .fpow a b <;>
    simp [Profile.reference, raiseIf, BinFn.issue, nanIssue, LiftLemmas.apply_fpow_float, hi, hn, Issue.isError]

omit [Boxes.Ambient] in
/-- `fmod` of an infinite dividend is NaN, whatever the divisor. -/
theorem LiftLemmas.fmod_of_inf {a : Int} (b : Int) (h : isInfCode a = true) :
    FloatCode.fmod a b = FloatCode.nan := by
  have hp := FloatCode.posInf_eq; have hn := FloatCode.negInf_eq
  have hi : FloatCode.infMag = FloatCode.maxMag + 1 := rfl
  simp only [isInfCode, Bool.or_eq_true, beq_iff_eq] at h
  unfold FloatCode.fmod FloatCode.finiteParts
  have hz := FloatCode.negZero_eq'
  have ha : a ≠ fp64.negZero := by
    show a ≠ FloatCode.negZero
    rcases h with rfl | rfl <;> omega
  have hm : FloatCode.infMag ≤ (a.natAbs - 1) / 2 := by
    rcases h with rfl | rfl <;> omega
  simp [ha, hm]

end Substrait
