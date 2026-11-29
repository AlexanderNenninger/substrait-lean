import Sverify.Analysis.AllowedAnalysis
import Sverify.Analysis.AnalysisCongr

/-!
# Fixed members: a tie-down above a class pick (ruling 301, D48)

A class pick (`MIN`, `MAX`, `QUANTILE_DISC`, a `GROUP BY` or `DISTINCT` key over
doubles) leaves its column's member open: `-0.0` or `0.0`, which NaN. The plan is
then determined up to the class (`Rel.detClass`), not exactly (`Rel.detPlan`). A
projection above the pick can fix the member again:

    CASE WHEN m = 0.0 THEN 0.0 WHEN isnan(m) THEN NaN ELSE m END

Where neither test holds, `m` is neither a zero nor a NaN, so its class has one
member, and the `ELSE` passes that member through.

A projection appends its expressions to its input's columns, so the picked column
stays beside its tie-down until an `emit` drops it. Fixedness is therefore per
column: `Rel.fixedCols` gives each column of a relation a flag, and
`Rel.allowed_view_perm` proves that every allowed result is `Rel.eval`'s up to row
order once each column without the flag is read up to its class (`Row.view`).
With every flag set the plan is determined exactly (`Rel.allowed_perm_eval_of_allFixed`),
which the report's `deterministic` reads beside `Rel.detPlan`.
-/

namespace Substrait

/-! ## One class, one member -/

mutual
/-- `canonV` leaves a canonical value alone. -/
theorem Value.canonV_idem : ∀ v : Value, v.canonV.canonV = v.canonV
  | .float c => by simp only [Value.canonV, FloatCode.canon_idem]
  | .list vs => by
    simp only [Value.canonV, List.map_map, Value.list.injEq]
    exact Value.canonV_idem_list vs
  | .struct vs => by
    simp only [Value.canonV, List.map_map, Value.struct.injEq]
    exact Value.canonV_idem_list vs
  | .null | .bool _ | .int _ | .date _ | .ts _ | .tod _ | .dec _ _ | .str _ => by
    simp [Value.canonV]

theorem Value.canonV_idem_list : ∀ vs : List Value,
    vs.map (fun v => v.canonV.canonV) = vs.map Value.canonV
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, Value.canonV_idem v, Value.canonV_idem_list vs]
end

/-- A double that is neither a zero nor a NaN is the one code of its class. -/
theorem FloatCode.eq_of_canon_eq {c d : Int} (hz : FloatCode.canon c ≠ 0)
    (hn : FloatCode.canon c ≠ FloatCode.nan) (h : FloatCode.canon d = FloatCode.canon c) :
    d = c := by
  have h0 : FloatCode.canon FloatCode.negZero = 0 := fp64.canon_negZero
  have h1 : FloatCode.canon FloatCode.negNan = FloatCode.nan := fp64.canon_negNan
  have hc : FloatCode.canon c = c := fp64.canon_eq_self
    ⟨fun e => hz (by rw [e]; exact h0), fun e => hn (by rw [e]; exact h1)⟩
  rw [hc] at h hz hn
  by_cases hd : d = FloatCode.negZero
  · subst hd; rw [h0] at h; exact absurd h.symm hz
  by_cases hd' : d = FloatCode.negNan
  · subst hd'; rw [h1] at h; exact absurd h.symm hn
  rwa [show FloatCode.canon d = d from fp64.canon_eq_self ⟨hd, hd'⟩] at h

/-- A value of an abstract value without lists and structs that is not a zero
and not a NaN is alone in its class. -/
theorem Value.lone_of_scalar {a : AVal} {v : Value} (hm : a.Mem v) (hl : a.list = false)
    (hs : a.struct = false) (hz : ∀ k, v = .float k → FloatCode.canon k ≠ 0)
    (hn : ∀ k, v = .float k → FloatCode.canon k ≠ FloatCode.nan) : v.Lone := by
  cases v
  case float c =>
    intro z hz'
    cases z <;> simp [Value.canonV] at hz'
    rw [FloatCode.eq_of_canon_eq (hz c rfl) (hn c rfl) hz']
  case list vs => exact absurd hm.1 (by simp [hl])
  case struct vs => exact absurd hm.1 (by simp [hs])
  all_goals (refine Value.lone_of_ne ?_ ?_ ?_ <;> intro _ h <;> cases h)

/-- The abstract value holds no double: no number, or numbers of another kind
(an integer, a date). -/
def AVal.noFloat (a : AVal) : Bool := a.int.isNone || a.nk.any (· != .float)

theorem AVal.not_mem_float {a : AVal} (h : a.noFloat = true) (c : Int) : ¬ a.Mem (.float c) := by
  rintro ⟨b, hb, -, hk⟩
  cases hn : a.nk with
  | none => simp [AVal.noFloat, hb, hn] at h
  | some k => cases k <;> simp_all [AVal.noFloat]

/-! ## A row read up to the class on some columns -/

/-- The row with each column `j` where `f j` is false read up to its class. -/
def Row.view (f : Nat → Bool) (x : Row) : Row :=
  x.mapIdx fun j v => if f j then v else v.canonV

theorem Row.length_view (f : Nat → Bool) (x : Row) : (Row.view f x).length = x.length := by
  simp [Row.view]

theorem Row.getD_view (f : Nat → Bool) (x : Row) (j : Nat) :
    (Row.view f x).getD j .null = if f j then x.getD j .null else (x.getD j .null).canonV := by
  simp only [Row.view, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  rcases x[j]? with _ | v <;> by_cases hf : f j <;> simp [hf, Value.canonV]

theorem Row.canon_view (f : Nat → Bool) (x : Row) : (Row.view f x).canon = x.canon := by
  apply List.ext_getElem (by simp [Row.view, Row.canon])
  intro j h₁ h₂
  simp only [Row.canon, Row.view, List.getElem_map, List.getElem_mapIdx]
  split
  · rfl
  · exact Value.canonV_idem _

theorem Row.view_eq_self {f : Nat → Bool} {x : Row} (h : ∀ j < x.length, f j = true) :
    Row.view f x = x := by
  apply List.ext_getElem (by simp [Row.view])
  intro j h₁ h₂
  simp [Row.view, h j h₂]

theorem Row.view_false (x : Row) : Row.view (fun _ => false) x = x.canon := by
  apply List.ext_getElem (by simp [Row.view, Row.canon])
  intro j h₁ h₂
  simp [Row.view, Row.canon]

theorem Row.view_congr {f g : Nat → Bool} {x : Row} (h : ∀ j < x.length, f j = g j) :
    Row.view f x = Row.view g x := by
  apply List.ext_getElem (by simp [Row.view])
  intro j h₁ h₂
  have hj : j < x.length := by simpa [Row.view] using h₁
  simp [Row.view, h j hj]

theorem Row.view_append (f : Nat → Bool) (x y : Row) :
    Row.view f (x ++ y) = Row.view f x ++ Row.view (fun j => f (j + x.length)) y := by
  simp only [Row.view, List.mapIdx_append]

/-- Rows equal on their view are equal up to the class. -/
theorem Row.canon_of_view {f : Nat → Bool} {x y : Row} (h : Row.view f x = Row.view f y) :
    x.canon = y.canon := by
  rw [← Row.canon_view f x, h, Row.canon_view]

/-- Rows equal on their view agree on every column with the flag. -/
theorem Row.getD_of_view {f : Nat → Bool} {x y : Row} (h : Row.view f x = Row.view f y) {j : Nat}
    (hj : f j = true) : x.getD j .null = y.getD j .null := by
  have := congrArg (·.getD j .null) h
  simpa only [Row.getD_view, hj, ↓reduceIte] using this

variable [Boxes.Ambient]

/-! ## What a condition tests -/

/-- The expressions a condition compares with `=` to a double literal of the
class `t` (`0.0`'s or NaN's, `FloatCode.canon`), under `OR`: where the condition
is not TRUE, none of them is in that class (`Expr.testsOf_sound`). `isnan(a)`
parses to `a = NaN`. -/
def Expr.testsOf (t : Int) : Expr → List Expr
  | .bin .or a b => a.testsOf t ++ b.testsOf t
  | .bin .eq a (.lit (.float c)) => if FloatCode.canon c = t then [a] else []
  | _ => []

theorem Expr.testsOf_sound {t : Int} {x : Row} (c : Expr) : ∀ {a : Expr}, a ∈ c.testsOf t →
    (c.eval x).isTrue = false → ∀ k, a.eval x = .float k → FloatCode.canon k ≠ t := by
  induction c
  case bin f l r ihl ihr =>
    intro a ha hc k hk
    cases f
    case or =>
      simp only [Expr.testsOf, List.mem_append] at ha
      have hlr : (or3 (l.eval x) (r.eval x)).isTrue = false := hc
      rw [isTrue_or3, Bool.or_eq_false_iff] at hlr
      rcases ha with h | h
      · exact ihl h hlr.1 k hk
      · exact ihr h hlr.2 k hk
    case eq =>
      cases r
      case lit v =>
        cases v
        case float c0 =>
          simp only [Expr.testsOf] at ha
          by_cases h0 : FloatCode.canon c0 = t
          · simp only [h0, ↓reduceIte, List.mem_singleton] at ha
            rw [ha] at hk
            intro he
            have hv : BinFn.apply .eq (Value.float k) (.float c0) =
                .bool (FloatCode.canon k == FloatCode.canon c0) := rfl
            have hc' : (BinFn.apply .eq (Value.float k) (.float c0)).isTrue = false := by
              rw [← hk]; exact hc
            rw [hv, he, h0] at hc'
            simp [Value.isTrue] at hc'
          · simp [h0] at ha
        all_goals simp [Expr.testsOf] at ha
      all_goals simp [Expr.testsOf] at ha
    all_goals simp [Expr.testsOf] at ha
  all_goals (intro a ha; simp [Expr.testsOf] at ha)

/-! ## Expressions whose member is fixed -/

/-- Does `e` give one value on rows that agree on the columns `f` flags and are
of one class on the others (`Row.view f`), where `env` describes the rows and
none of `zs` is a zero and none of `ns` a NaN? A literal, a flagged column, a
function of such expressions, and a `CASE` whose condition reads the row only up
to the class (`Expr.canonSafe`) or is itself fixed. A column without the flag is
fixed where `env` holds no list or struct there and either holds no double
(`AVal.noFloat`: an integer key beside the tie-down) or enclosing conditions
have ruled out both its zero and its NaN (the tie-down's pass-through): its
class has one member. -/
def Expr.fixedIn (env : List AVal) (f : Nat → Bool) (zs ns : List Expr) : Expr → Bool
  | .lit _ => true
  | .field j => f j || (!(env.getD j AVal.top).list && !(env.getD j AVal.top).struct &&
      ((env.getD j AVal.top).noFloat ||
        (decide (Expr.field j ∈ zs) && decide (Expr.field j ∈ ns))))
  | .un _ a => a.fixedIn env f zs ns
  | .bin _ a b => a.fixedIn env f zs ns && b.fixedIn env f zs ns
  | .ifThen c t e => (c.canonSafe || c.fixedIn env f zs ns) && t.fixedIn env f zs ns &&
      e.fixedIn env f (c.testsOf 0 ++ zs) (c.testsOf FloatCode.nan ++ ns)
  | .hof _ _ _ => false

/-- **A fixed expression gives one value on rows of one view** (ruling 301). -/
theorem Expr.fixedIn_eval {env : List AVal} {f : Nat → Bool} {x y : Row} (hx : EnvMem env x)
    (h : Row.view f x = Row.view f y) (e : Expr) : ∀ (zs ns : List Expr),
      e.fixedIn env f zs ns = true →
      (∀ a ∈ zs, ∀ k, a.eval x = .float k → FloatCode.canon k ≠ 0) →
      (∀ a ∈ ns, ∀ k, a.eval x = .float k → FloatCode.canon k ≠ FloatCode.nan) →
      e.eval x = e.eval y := by
  have hc := Row.canon_of_view h
  induction e with
  | lit v => intros; rfl
  | field j =>
    intro zs ns hs hz hn
    simp only [Expr.fixedIn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hs
    rcases hs with hj | ⟨⟨hl, hst⟩, hnf | ⟨hzj, hnj⟩⟩
    · exact Row.getD_of_view h hj
    · have hm := hx j
      exact (Value.lone_of_scalar hm hl hst
        (fun k hk => absurd (hk ▸ hm) (AVal.not_mem_float hnf k))
        (fun k hk => absurd (hk ▸ hm) (AVal.not_mem_float hnf k))
        _ (getD_canonV_of_canon hc j).symm).symm
    · exact (Value.lone_of_scalar (hx j) hl hst (fun k hk => hz _ hzj k hk)
        (fun k hk => hn _ hnj k hk) _ (getD_canonV_of_canon hc j).symm).symm
  | un g a iha =>
    intro zs ns hs hz hn
    simp only [Expr.fixedIn] at hs
    simp only [Expr.eval]; rw [iha zs ns hs hz hn]
  | bin g a b iha ihb =>
    intro zs ns hs hz hn
    simp only [Expr.fixedIn, Bool.and_eq_true] at hs
    simp only [Expr.eval]; rw [iha zs ns hs.1 hz hn, ihb zs ns hs.2 hz hn]
  | ifThen c t e ihc iht ihe =>
    intro zs ns hs hz hn
    simp only [Expr.fixedIn, Bool.and_eq_true, Bool.or_eq_true] at hs
    obtain ⟨⟨hcs, ht⟩, he⟩ := hs
    have hceq : c.eval x = c.eval y := by
      rcases hcs with hcs | hcs
      · exact Expr.canonSafe_eval hc c hcs
      · exact ihc zs ns hcs hz hn
    show (if (c.eval x).isTrue then t.eval x else e.eval x) =
      (if (c.eval y).isTrue then t.eval y else e.eval y)
    rw [← hceq]
    cases hct : (c.eval x).isTrue
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ihe _ _ he (fun a ha k hk => ?_) (fun a ha k hk => ?_)
      · rcases List.mem_append.mp ha with ha | ha
        · exact Expr.testsOf_sound c ha hct k hk
        · exact hz a ha k hk
      · rcases List.mem_append.mp ha with ha | ha
        · exact Expr.testsOf_sound c ha hct k hk
        · exact hn a ha k hk
    · exact iht zs ns ht hz hn
  | hof g l b _ _ =>
    intro zs ns hs
    simp [Expr.fixedIn] at hs

/-! ## Which columns of a relation have one member -/

/-- A projection's flags: its input's, then one for each expression that is
fixed over them (`Expr.fixedIn`). -/
def Rel.projectFlags (env : List AVal) (n : Nat) (f : Nat → Bool) (es : List Expr) :
    Nat → Bool :=
  fun j => if j < n then f j else (es.map fun e => e.fixedIn env f [] []).getD (j - n) false

/-- An `emit`'s flags: the flags of the columns it selects. -/
def Rel.emitFlags (f : Nat → Bool) (m : List Nat) : Nat → Bool :=
  fun j => f (m.getD j 0)

/-- The flags of a relation the analysis knows no more of: every column where it
is determined exactly (`Rel.detPlan`); none where it is determined up to the
class (`Rel.detClass`); otherwise what its operator gives (`o`). -/
def Rel.fixedOr (cat : Catalog) (A : String → List AVal) (F : String → List Fact)
    (K : TableCond) (r : Rel) (o : Option (Nat → Bool)) : Option (Nat → Bool) :=
  if r.detPlan cat A F K then some fun _ => true
  else match o with
    | some f => some f
    | none => if r.detClass cat A F K then some fun _ => false else none

/-- **Which columns of `r` have one member on every allowed result** (ruling
301): `none` where `r` is not determined up to the class; `some f` where every
allowed result is `Rel.eval`'s up to row order and up to the class on each
column `j` with `f j` false (`Rel.allowed_view_perm`). A filter whose condition
reads its input up to the class or is fixed keeps its input's flags, as an
`ORDER BY` does; a projection appends one flag per expression, where each
expression is fixed or class-congruent; an `emit` selects flags. -/
def Rel.fixedCols (cat : Catalog) (A : String → List AVal) (F : String → List Fact)
    (K : TableCond) : Rel → Option (Nat → Bool)
  | .filter r c => Rel.fixedOr cat A F K (.filter r c) ((r.fixedCols cat A F K).bind fun f =>
      if c.canonSafe || c.fixedIn (r.aeval cat A F .none) f [] [] then some f else none)
  | .project r es => Rel.fixedOr cat A F K (.project r es) ((r.fixedCols cat A F K).bind fun f =>
      if es.all (fun e => e.fixedIn (r.aeval cat A F .none) f [] [] || e.classCongr) then
        some (Rel.projectFlags (r.aeval cat A F .none) (r.arity cat) f es)
      else none)
  | .emit r m => Rel.fixedOr cat A F K (.emit r m)
      ((r.fixedCols cat A F K).map fun f => Rel.emitFlags f m)
  | .orderBy r keys => Rel.fixedOr cat A F K (.orderBy r keys) (r.fixedCols cat A F K)
  | r => Rel.fixedOr cat A F K r none

/-- Does every column of `r` have one member on every allowed result? -/
def Rel.allFixed (cat : Catalog) (A : String → List AVal) (F : String → List Fact)
    (K : TableCond) (r : Rel) : Bool :=
  match r.fixedCols cat A F K with
  | some f => (List.range (r.arity cat)).all f
  | none => false

/-! ## Soundness -/

omit [Boxes.Ambient] in
theorem filterMap_congr_on {α γ : Type} {G G' : α → Option γ} :
    ∀ {l : List α}, (∀ x ∈ l, G' x = G x) → l.filterMap G' = l.filterMap G
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr_on fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [Boxes.Ambient] in
/-- `perm_filterMap_of_perm_map` for a map that reads its argument up to `c` only
on the elements of `P`, where `P` holds on the second list and is closed under
`c`. -/
theorem perm_filterMap_of_perm_map_on {α β γ : Type} [DecidableEq α] {c : α → β}
    {G : α → Option γ} {P : α → Prop} (hP : ∀ x y, c x = c y → P y → P x)
    (hG : ∀ x y, P x → P y → c x = c y → G x = G y) {l l' : List α}
    (hl' : ∀ y ∈ l', P y) (h : (l.map c).Perm (l'.map c)) :
    (l.filterMap G).Perm (l'.filterMap G) := by
  classical
  have hl : ∀ x ∈ l, P x := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (h.subset (List.mem_map_of_mem (f := c) hx))
    exact hP x y hxy.symm (hl' y hy)
  let G' : α → Option γ := fun x => if P x then G x else none
  have hG' : ∀ x y, c x = c y → G' x = G' y := fun x y hxy => by
    by_cases hy : P y
    · have hx := hP x y hxy hy
      simp only [G', hx, hy, ↓reduceIte]
      exact hG x y hx hy hxy
    · have hx : ¬P x := fun hx => hy (hP y x hxy.symm hx)
      simp only [G', hx, hy, ↓reduceIte]
  have e₁ : l.filterMap G' = l.filterMap G := filterMap_congr_on fun x hx => by simp [G', hl x hx]
  have e₂ : l'.filterMap G' = l'.filterMap G :=
    filterMap_congr_on fun x hx => by simp [G', hl' x hx]
  rw [← e₁, ← e₂]
  exact perm_filterMap_of_perm_map hG' h

omit [Boxes.Ambient] in
theorem perm_map_of_perm_map_on {α β γ : Type} [DecidableEq α] {c : α → β}
    {G : α → γ} {P : α → Prop} (hP : ∀ x y, c x = c y → P y → P x)
    (hG : ∀ x y, P x → P y → c x = c y → G x = G y) {l l' : List α}
    (hl' : ∀ y ∈ l', P y) (h : (l.map c).Perm (l'.map c)) : (l.map G).Perm (l'.map G) := by
  have := perm_filterMap_of_perm_map_on (G := fun x => some (G x)) hP
    (fun x y hx hy hxy => by rw [hG x y hx hy hxy]) hl' h
  simpa [List.filterMap_eq_map] using this

/-- A projection over rows of one view gives rows of one view. -/
theorem Row.view_project {env : List AVal} {n : Nat} {f : Nat → Bool} {es : List Expr}
    (hes : es.all (fun e => e.fixedIn env f [] [] || e.classCongr) = true) {x y : Row}
    (hx : EnvMem env x) (hxn : x.length = n) (hyn : y.length = n)
    (h : Row.view f x = Row.view f y) :
    Row.view (Rel.projectFlags env n f es) (x ++ es.map (·.eval x)) =
      Row.view (Rel.projectFlags env n f es) (y ++ es.map (·.eval y)) := by
  have hc := Row.canon_of_view h
  have hpre : ∀ z : Row, z.length = n → Row.view (Rel.projectFlags env n f es) z = Row.view f z :=
    fun z hz => Row.view_congr fun j hj => by
      simp only [Rel.projectFlags, show j < n from hz ▸ hj, ↓reduceIte]
  rw [Row.view_append, Row.view_append, hpre x hxn, hpre y hyn, h, hxn, hyn]
  congr 1
  apply List.ext_getElem (by simp [Row.view])
  intro j h₁ h₂
  have hj : j < es.length := by simpa [Row.view] using h₁
  have hnl : ¬(j + n < n) := by omega
  simp only [Row.view, List.getElem_mapIdx, List.getElem_map, Rel.projectFlags, hnl,
    ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  have hall := List.all_eq_true.mp hes es[j] (List.getElem_mem hj)
  by_cases hfx : es[j].fixedIn env f [] [] = true
  · simp only [hfx, ↓reduceIte]
    exact Expr.fixedIn_eval hx h es[j] [] [] hfx (by simp) (by simp)
  · have hfx' : es[j].fixedIn env f [] [] = false := by simpa using hfx
    simp only [hfx', Bool.false_or] at hall
    simp only [hfx', Bool.false_eq_true, ↓reduceIte]
    exact Expr.classCongr_canonV hc hall

/-- The flags `Rel.fixedOr` gives: every column where `r` is determined exactly,
none where it is determined up to the class, or its operator's. -/
theorem Rel.view_perm_of_fixedOr {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) {r : Rel} {o : Option (Nat → Bool)} {f : Nat → Bool} (hwf : r.WF cat)
    (h : Rel.fixedOr cat A F K r o = some f)
    (hstep : o = some f → ∀ {out : Relation}, r.Allowed cat out →
      (out.map (Row.view f)).Perm ((r.eval cat).map (Row.view f))) :
    ∀ {out : Relation}, r.Allowed cat out →
      (out.map (Row.view f)).Perm ((r.eval cat).map (Row.view f)) := by
  intro out ho
  by_cases hd : r.detPlan cat A F K = true
  · have hf : f = fun _ => true := by
      simp only [Rel.fixedOr, hd, ↓reduceIte, Option.some.injEq] at h; exact h.symm
    subst hf
    have hid : Row.view (fun _ => true) = id := funext fun x => Row.view_eq_self fun _ _ => rfl
    rw [hid, List.map_id, List.map_id]
    exact Rel.allowed_perm_eval hcat hA hF hK hwf hd ho
  · cases o with
    | some g =>
      have hg : some g = some f := by
        simpa only [Rel.fixedOr, hd, Bool.false_eq_true, ↓reduceIte] using h
      exact hstep hg ho
    | none =>
      by_cases hc : r.detClass cat A F K = true
      · have hf : f = fun _ => false := by
          simp only [Rel.fixedOr, hd, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact h.symm
        subst hf
        have hcan : Row.view (fun _ => false) = Row.canon := funext Row.view_false
        rw [hcan]
        exact Rel.allowed_canon_perm_eval hcat hA hF hK hwf hc ho
      · simp [Rel.fixedOr, hd, hc] at h

/-- **Every allowed result is `Rel.eval`'s up to row order and, on each column
without a flag, up to the class** (ruling 301). -/
theorem Rel.allowed_view_perm {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) :
    ∀ {r : Rel} {f : Nat → Bool}, r.WF cat → r.fixedCols cat A F K = some f →
      ∀ {out : Relation}, r.Allowed cat out →
        (out.map (Row.view f)).Perm ((r.eval cat).map (Row.view f))
  | .filter r c, f, hwf, h => by
    simp only [Rel.fixedCols] at h
    refine Rel.view_perm_of_fixedOr hcat hA hF hK hwf h fun hs => ?_
    rintro _ ⟨i, hi, rfl⟩
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨g, hg, hs⟩ := hs
    split at hs
    · next hcond =>
      have hgf : g = f := Option.some.inj hs
      subst hgf
      have ih := Rel.allowed_view_perm hcat hA hF hK hwf.1 hg hi
      let env := r.aeval cat A F .none
      simp only [Rel.eval, filter_map_eq_filterMap]
      refine perm_filterMap_of_perm_map_on (c := Row.view g) (P := EnvMem env)
        (fun x y hxy hy => EnvMem.of_canon hy (Row.canon_of_view hxy))
        (fun x y hx _ hxy => ?_)
        (fun y hy => Rel.aeval_sound (sz := false) hcat hA hF (WindowKeys.none_soundAll cat)
          hwf.1 (fun h => by cases h) y hy) ih
      have hce : c.eval x = c.eval y := by
        rcases Bool.or_eq_true_iff.mp hcond with hcs | hcf
        · exact Expr.canonSafe_eval (Row.canon_of_view hxy) c hcs
        · exact Expr.fixedIn_eval hx hxy c [] [] hcf (by simp) (by simp)
      rw [hce, hxy]
    · cases hs
  | .project r es, f, hwf, h => by
    simp only [Rel.fixedCols] at h
    refine Rel.view_perm_of_fixedOr hcat hA hF hK hwf h fun hs => ?_
    rintro _ ⟨i, hi, rfl⟩
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨g, hg, hs⟩ := hs
    split at hs
    · next hes =>
      have hgf : Rel.projectFlags (r.aeval cat A F .none) (r.arity cat) g es = f := Option.some.inj hs
      subst hgf
      have ih := Rel.allowed_view_perm hcat hA hF hK hwf.1 hg hi
      let env := r.aeval cat A F .none
      simp only [Rel.eval, List.map_map]
      refine perm_map_of_perm_map_on (c := Row.view g)
        (P := fun x => EnvMem env x ∧ x.length = r.arity cat)
        (fun x y hxy hy => ⟨EnvMem.of_canon hy.1 (Row.canon_of_view hxy), by
          rw [← Row.length_view g x, hxy, Row.length_view, hy.2]⟩)
        (fun x y hx hy hxy => Row.view_project hes hx.1 hx.2 hy.2 hxy)
        (fun y hy => ⟨Rel.aeval_sound (sz := false) hcat hA hF (WindowKeys.none_soundAll cat)
          hwf.1 (fun h => by cases h) y hy, Rel.eval_arity hcat hwf.1 y hy⟩) ih
    · cases hs
  | .emit r m, f, hwf, h => by
    simp only [Rel.fixedCols] at h
    refine Rel.view_perm_of_fixedOr hcat hA hF hK hwf h fun hs => ?_
    rintro _ ⟨i, hi, rfl⟩
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨g, hg, rfl⟩ := hs
    have ih := Rel.allowed_view_perm hcat hA hF hK hwf.1 hg hi
    simp only [Rel.eval, List.map_map]
    refine perm_map_of_perm_map (c := Row.view g) (fun x y hxy => ?_) ih
    have hc := Row.canon_of_view hxy
    apply List.ext_getElem (by simp [Row.view])
    intro j h₁ h₂
    have hj : j < m.length := by simpa [Row.view] using h₁
    simp only [Function.comp_apply, Row.view, List.getElem_mapIdx, List.getElem_map,
      Rel.emitFlags, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    by_cases hf : g m[j] = true
    · simp only [hf, ↓reduceIte]; exact Row.getD_of_view hxy hf
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact getD_canonV_of_canon hc _
  | .orderBy r keys, f, hwf, h => by
    simp only [Rel.fixedCols] at h
    refine Rel.view_perm_of_fixedOr hcat hA hF hK hwf h fun hs => ?_
    rintro _ ⟨i, hi, hp, _⟩
    have ih := Rel.allowed_view_perm hcat hA hF hK hwf.1 hs hi
    exact (hp.map _).trans (ih.trans ((List.mergeSort_perm _ _).symm.map _))
  | .read _, _, hwf, h | .values _ _, _, hwf, h | .cross _ _, _, hwf, h
  | .join _ _ _ _, _, hwf, h | .fetch _ _ _, _, hwf, h | .unionAll _ _, _, hwf, h
  | .window _ _ _ _, _, hwf, h | .semi _ _ _ _, _, hwf, h | .distinct _, _, hwf, h
  | .aggregate _ _ _, _, hwf, h | .unnest _ _, _, hwf, h => by
    simp only [Rel.fixedCols] at h
    exact Rel.view_perm_of_fixedOr hcat hA hF hK hwf h fun hs => by cases hs

/-- **With every column fixed, every allowed result is `Rel.eval`'s up to row
order** (ruling 301): the report's `deterministic` beside `Rel.detPlan`. -/
theorem Rel.allowed_perm_eval_of_allFixed {cat : Catalog} (hcat : cat.WF)
    {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {K : TableCond}
    (hK : K.Hold cat) {r : Rel} (hwf : r.WF cat) (hd : r.allFixed cat A F K = true)
    {out : Relation} (h : r.Allowed cat out) : out.Perm (r.eval cat) := by
  unfold Rel.allFixed at hd
  split at hd
  · next f hf =>
    have hall : ∀ j < r.arity cat, f j = true := fun j hj =>
      List.all_eq_true.mp hd j (List.mem_range.mpr hj)
    have hv := Rel.allowed_view_perm hcat hA hF hK hwf hf h
    have hev : ∀ y ∈ r.eval cat, Row.view f y = y := fun y hy =>
      Row.view_eq_self fun j hj => hall j (Rel.eval_arity hcat hwf y hy ▸ hj)
    have hout : ∀ x ∈ out, Row.view f x = x := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (hv.subset (List.mem_map_of_mem (f := Row.view f) hx))
      have hlen : x.length = r.arity cat := by
        rw [← Row.length_view f x, ← hxy, Row.length_view, Rel.eval_arity hcat hwf y hy]
      exact Row.view_eq_self fun j hj => hall j (hlen ▸ hj)
    have e₁ : out.map (Row.view f) = out := by rw [List.map_congr_left hout]; simp
    have e₂ : (r.eval cat).map (Row.view f) = r.eval cat := by
      rw [List.map_congr_left hev]; simp
    rwa [e₁, e₂] at hv
  · cases hd

/-! ## The analysis reads only the catalog's arities -/

theorem Rel.fixedCols_congr {c cat : Catalog} (h : ∀ t, (c t).arity = (cat t).arity)
    (A : String → List AVal) (F : String → List Fact) (K : TableCond) :
    ∀ r : Rel, r.fixedCols c A F K = r.fixedCols cat A F K
  | .filter r _ => by
    simp only [Rel.fixedCols, Rel.fixedOr, Rel.detPlan_congr h, Rel.detClass_congr h,
      Rel.fixedCols_congr h A F K r, (Rel.aeval_congr h A F .none false r).1]
  | .project r _ => by
    simp only [Rel.fixedCols, Rel.fixedOr, Rel.detPlan_congr h, Rel.detClass_congr h,
      Rel.fixedCols_congr h A F K r, (Rel.aeval_congr h A F .none false r).1, Rel.arity_congr h r]
  | .emit r _ | .orderBy r _ => by
    simp only [Rel.fixedCols, Rel.fixedOr, Rel.detPlan_congr h, Rel.detClass_congr h,
      Rel.fixedCols_congr h A F K r]
  | .read _ | .values _ _ | .cross _ _ | .join _ _ _ _ | .fetch _ _ _ | .unionAll _ _
  | .window _ _ _ _ | .semi _ _ _ _ | .distinct _ | .aggregate _ _ _ | .unnest _ _ => by
    simp only [Rel.fixedCols, Rel.fixedOr, Rel.detPlan_congr h, Rel.detClass_congr h]

theorem Rel.allFixed_congr {c cat : Catalog} (h : ∀ t, (c t).arity = (cat t).arity)
    (A : String → List AVal) (F : String → List Fact) (K : TableCond) (r : Rel) :
    r.allFixed c A F K = r.allFixed cat A F K := by
  simp only [Rel.allFixed, Rel.fixedCols_congr h A F K r, Rel.arity_congr h r]

/-! ## The suggested tie-down -/

/-- The tie-down of column `j` the report suggests (`tieDownSql`):
`CASE WHEN $j = 0.0 THEN 0.0 WHEN isnan($j) THEN NaN ELSE $j END`. -/
def Expr.tieDown (j : Nat) : Expr :=
  .ifThen (.bin .eq (.field j) (.lit (.float 0))) (.lit (.float 0))
    (.ifThen (.bin .eq (.field j) (.lit (.float FloatCode.nan))) (.lit (.float FloatCode.nan))
      (.field j))

/-- The tie-down of the column `col` in SQL, as the report suggests it. -/
def tieDownSql (col : String) : String :=
  s!"CASE WHEN {col} = 0.0 THEN 0.0 WHEN isnan({col}) THEN CAST('NaN' AS DOUBLE) ELSE {col} END"

-- The suggestion is fixed over a picked double column, and over one beside
-- other columns: the report never suggests a form the check rejects.
#guard (Expr.tieDown 0).fixedIn [{ int := some Bound.top, nk := some .float }] (fun _ => false) [] []
#guard (Expr.tieDown 2).fixedIn [AVal.top, AVal.top, { null := true, int := some Bound.top }]
  (fun _ => false) [] []
-- A key column beside it that holds no double is fixed by its type (the GROUP
-- BY key of the picked aggregate): an integer, a string, a decimal, a date, a
-- boolean, an all-NULL column. A double key without its tie-down is not, nor
-- an untyped one.
#guard [({ int := some Bound.top, nk := some .int } : AVal), { str := true },
    { int := some Bound.top, nk := some (.dec 2) }, { int := some Bound.top, nk := some .date },
    { tt := true, ff := true }, { null := true }].all fun a =>
  (Expr.field 0).fixedIn [a] (fun _ => false) [] [] &&
    (Expr.tieDown 1).fixedIn [a, { int := some Bound.top, nk := some .float }] (fun _ => false) [] []
#guard !(Expr.field 0).fixedIn [{ int := some Bound.top, nk := some .float }] (fun _ => false) [] []
#guard !(Expr.field 0).fixedIn [{ int := some Bound.top }] (fun _ => false) [] []
-- Without the NaN test the member stays open, and over a list it does too.
#guard !(Expr.ifThen (.bin .eq (.field 0) (.lit (.float 0))) (.lit (.float 0)) (.field 0)).fixedIn
  [{ int := some Bound.top }] (fun _ => false) [] []
#guard !(Expr.tieDown 0).fixedIn [{ list := true }] (fun _ => false) [] []

end Substrait
