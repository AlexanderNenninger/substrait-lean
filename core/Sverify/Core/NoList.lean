import Sverify.Core.AllowedP
import Sverify.Core.Kinds

/-!
# Where a list may occur (ruling 310 (1))

The counterpart of `NoDouble.lean` for lists. `list_null_order` is in scope
only where an argument is a list or a struct (`Value.mayList`, `optionScope`),
so a plan in which no value is one never meets it. `mayList` of everything
static (`Kind`, `Expr`, `Measure`, `WinFn`, `Rel`) holds wherever a list or a
struct may arise: a literal one, a function that makes one (`makesList`), a
lambda, or an input column whose kind may be one. A struct counts as a list,
as `Value.mayList` counts it.

`Value.mayList` reads a value's constructor only. A function that makes no
list gives none on arguments that are none: the lemmas below check that per
function, so a new function that makes a list fails them until it is listed
in `makesList`.

`Rel.noLists_of_allowed`: every result the reference allows for a plan
without lists holds none. The no-list absorber of the engine's report
(`Rel.not_hitsAll_of_noList`) builds on it.
-/

namespace Substrait

/-- No value of the rows is a list or a struct. -/
def NoLists (rows : Relation) : Prop := ∀ row ∈ rows, ∀ v ∈ row, v.mayList = false

theorem NoLists.sub {rows rows' : Relation} (h : NoLists rows) (hs : ∀ row ∈ rows', row ∈ rows) :
    NoLists rows' := fun row hr => h row (hs row hr)

theorem NoLists.perm {rows rows' : Relation} (h : NoLists rows) (hp : rows'.Perm rows) :
    NoLists rows' := h.sub fun _ hr => hp.mem_iff.mp hr

theorem NoLists.append_row {x y : Row} (hx : ∀ v ∈ x, v.mayList = false)
    (hy : ∀ v ∈ y, v.mayList = false) : ∀ v ∈ x ++ y, v.mayList = false := fun v hv => by
  rcases List.mem_append.mp hv with h | h
  · exact hx v h
  · exact hy v h

theorem NoLists.cross {x y : Relation} (hx : NoLists x) (hy : NoLists y) :
    NoLists (crossRows x y) := fun row hrow => by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_crossRows.mp hrow
  exact NoLists.append_row (hx a ha) (hy b hb)

theorem Value.mayList_null : Value.null.mayList = false := rfl

theorem mayList_getD {row : Row} (hr : ∀ v ∈ row, v.mayList = false) (i : Nat) :
    (row.getD i .null).mayList = false := by
  rw [List.getD_eq_getElem?_getD]
  cases h : row[i]? with
  | none => rfl
  | some v => exact hr v (List.mem_of_getElem? h)

theorem Value.mayList_canonV {v : Value} (h : v.mayList = false) : v.canonV.mayList = false := by
  cases v <;> simp_all [Value.canonV, Value.mayList]

/-! ## Kinds -/

/-- A kind whose values may be lists or structs: one, a kind the parser does
not know, or an opaque column (any image). -/
def Kind.mayList : Kind → Bool
  | .list _ | .struct _ | .other | .opaque => true
  | _ => false

/-- **A value of a kind that is no list is none.** -/
theorem Value.mayList_of_hasKind {k : Kind} {v : Value} (h : v.hasKind k = true)
    (hk : k.mayList = false) : v.mayList = false := by
  cases v <;> cases k <;> simp_all [Value.hasKind, Value.mayList, Kind.mayList]

/-! ## Functions -/

variable [Boxes.Ambient]

/-- The functions that may give a list or a struct on arguments that are
none: a black box. Each other one gives none (`UnFn.apply_mayList`). -/
def UnFn.makesList : UnFn → Bool
  | .bbox _ => true
  | _ => false

/-- As `UnFn.makesList`: a pair (a struct), a list function and a black box. -/
def BinFn.makesList : BinFn → Bool
  | .pair | .listFn _ | .bbox2 _ => true
  | _ => false

/-- As `UnFn.makesList`: `collect` and a black box. `MIN`, `MAX`,
`QUANTILE_DISC` and the picks pass their argument through. -/
def AggFn.makesList : AggFn → Bool
  | .collect | .bbox _ => true
  | _ => false

theorem UnFn.apply_mayList {f : UnFn} (hf : f.makesList = false) {v : Value}
    (hv : v.mayList = false) : (f.apply v).mayList = false := by
  unfold UnFn.apply
  split <;> (try split) <;> (try split) <;> simp_all [Value.mayList, UnFn.makesList, Value.flatten]
  all_goals (cases v <;> simp_all)

omit [Boxes.Ambient] in
theorem and3_mayList (v w : Value) : (and3 v w).mayList = false := by
  unfold and3; split <;> rfl

omit [Boxes.Ambient] in
theorem or3_mayList (v w : Value) : (or3 v w).mayList = false := by
  unfold or3; split <;> rfl

theorem BinFn.apply_mayList {f : BinFn} (hf : f.makesList = false) {v w : Value}
    (hv : v.mayList = false) (hw : w.mayList = false) : (f.apply v w).mayList = false := by
  unfold BinFn.apply
  split
  case _ => simp [BinFn.makesList] at hf
  case _ => rcases Value.pick_mem (better := Value.ltB) v w with h | h <;> rw [h] <;> assumption
  case _ => rcases Value.pick_mem (better := fun a b => Value.ltB b a) v w with h | h <;> rw [h] <;>
    assumption
  case _ => exact and3_mayList v w
  case _ => exact or3_mayList v w
  all_goals (try split) <;> (try split) <;> simp_all [Value.mayList, BinFn.makesList] <;> (try split) <;> simp_all [Value.mayList]

/-- May a list or a struct occur in `e`'s value or in a call's arguments? A
lambda reads list elements. -/
def Expr.mayList : Expr → Bool
  | .lit v => v.mayList
  | .field _ => false
  | .un f a => f.makesList || a.mayList
  | .bin f a b => f.makesList || a.mayList || b.mayList
  | .ifThen c t e => c.mayList || t.mayList || e.mayList
  | .hof _ _ _ => true

/-- **An expression without lists gives none** on a row without one. -/
theorem Expr.eval_mayList : ∀ {e : Expr}, e.mayList = false → ∀ {row : Row},
    (∀ v ∈ row, v.mayList = false) → (e.eval row).mayList = false
  | .lit _, he, _, _ => by simpa [Expr.eval, Expr.mayList] using he
  | .field i, _, _, hr => mayList_getD hr i
  | .un _ _, he, _, hr => by
    simp only [Expr.mayList, Bool.or_eq_false_iff] at he
    exact UnFn.apply_mayList he.1 (Expr.eval_mayList he.2 hr)
  | .bin _ _ _, he, _, hr => by
    simp only [Expr.mayList, Bool.or_eq_false_iff] at he
    exact BinFn.apply_mayList he.1.1 (Expr.eval_mayList he.1.2 hr) (Expr.eval_mayList he.2 hr)
  | .ifThen _ _ _, he, _, hr => by
    simp only [Expr.mayList, Bool.or_eq_false_iff] at he
    simp only [Expr.eval]
    split
    · exact Expr.eval_mayList he.1.2 hr
    · exact Expr.eval_mayList he.2 hr
  | .hof _ _ _, he, _, _ => by simp [Expr.mayList] at he

theorem Expr.eval_mayList_list {es : List Expr} (he : es.any Expr.mayList = false) {row : Row}
    (hr : ∀ v ∈ row, v.mayList = false) : ∀ v ∈ es.map (·.eval row), v.mayList = false := by
  intro v hv
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hv
  simp only [List.any_eq_false, Bool.not_eq_true] at he
  exact Expr.eval_mayList (he e hmem) hr

/-- A measure without lists: its function makes none, and its argument and
filter hold none. -/
def Measure.mayList (m : Measure) : Bool :=
  m.fn.makesList || m.arg.mayList || (m.filter.map Expr.mayList).getD false

/-- The values a measure without lists aggregates are none. -/
theorem Measure.inputs_mayList {m : Measure} (hm : m.arg.mayList = false) {rows : Relation}
    (hr : NoLists rows) : ∀ v ∈ m.inputs rows, v.mayList = false := by
  have hk : NoLists (m.kept rows) := by
    unfold Measure.kept; split
    · exact hr
    · exact hr.sub fun row h => (List.mem_filter.mp h).1
  have hv : ∀ v ∈ ((m.kept rows).map fun row => m.arg.eval row).filter (· != .null),
      v.mayList = false := fun v h => by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact Expr.eval_mayList hm (hk row hrow)
  unfold Measure.inputs
  split
  · exact fun v h => hv v (canonReps_sub h)
  · exact hv

omit [Boxes.Ambient] in
theorem varOf_mayList (sample sqrt : Bool) (vs : List Value) : (varOf sample sqrt vs).mayList = false := by
  unfold varOf; dsimp only; split <;> (try split) <;> (try dsimp only) <;> (try split) <;> rfl

omit [Boxes.Ambient] in
theorem covOf_mayList (sample : Bool) (vs : List Value) : (covOf sample vs).mayList = false := by
  unfold covOf; dsimp only; split <;> (try split) <;> (try dsimp only) <;> (try split) <;> rfl

omit [Boxes.Ambient] in
theorem corrOf_mayList (vs : List Value) : (corrOf vs).mayList = false := by
  unfold corrOf; dsimp only; split <;> (try split) <;> (try dsimp only) <;> (try split) <;> rfl

omit [Boxes.Ambient] in
theorem contValue_mayList (num scale : Nat) (s : List Value) : (contValue num scale s).mayList = false := by
  unfold contValue
  cases contNeighbours num scale s with
  | none => rfl
  | some p => obtain ⟨l, h, w⟩ := p; dsimp only; split <;> rfl

theorem AggFn.apply_mayList {f : AggFn} (hf : f.makesList = false) {vs : List Value}
    (hvs : ∀ v ∈ vs, v.mayList = false) : (f.apply vs).mayList = false := by
  by_cases hc : f.classPick = true
  · rcases AggFn.apply_mem_of_classPick hc vs with h | h
    · exact hvs _ h
    · rw [h]; rfl
  · cases vs with
    | nil => cases f <;> simp_all [AggFn.apply, AggFn.makesList, Value.mayList]
    | cons w ws =>
      cases f with
      | sum =>
        simp only [AggFn.apply, sumOf]; split <;> (try split) <;> simp [Value.mayList]
      | pick last =>
        simp only [AggFn.apply]; split
        · exact hvs _ (List.getLast_mem _)
        · exact hvs _ (List.mem_cons_self ..)
      | mode =>
        simp only [AggFn.apply, modeOf]
        rcases List.mem_cons.mp (pickFold_mem _ _ _) with h | h
        · rw [h]; exact hvs _ (List.mem_cons_self ..)
        · exact hvs _ (mem_dedup.mp h)
      | var => exact varOf_mayList ..
      | cov => exact covOf_mayList ..
      | corr => exact corrOf_mayList ..
      | quantile cont _ _ => cases cont <;> simp_all [AggFn.classPick, AggFn.apply, contValue_mayList]
      | _ => simp_all [AggFn.apply, AggFn.makesList, AggFn.classPick, Value.mayList]

/-- A pick of an aggregate without lists is none. -/
theorem AggFn.Picks.mayList {f : AggFn} (hf : f.makesList = false) {vs : List Value}
    (hvs : ∀ v ∈ vs, v.mayList = false) {v : Value} (h : f.Picks vs v) : v.mayList = false := by
  have ha := AggFn.apply_mayList hf hvs
  rcases h with rfl | ⟨-, -, hv | rfl⟩
  · exact ha
  · exact hvs v hv
  · exact Value.mayList_canonV ha

/-- What the reference allows an aggregate without lists is none. -/
theorem AggFn.Allowed.mayList {f : AggFn} (hf : f.makesList = false) {vs : List Value}
    (hvs : ∀ v ∈ vs, v.mayList = false) {v : Value} (h : f.Allowed vs v) : v.mayList = false := by
  unfold AggFn.Allowed at h
  split at h
  · split at h
    · rw [h]; rfl
    · simp only [contAllowed, contAllowedOf] at h
      split at h
      · obtain ⟨c, rfl, -⟩ := h; rfl
      · rw [h]; rfl
  · exact h.mayList hf hvs

theorem Measure.Allowed.mayList {m : Measure} (hm : m.mayList = false) {rows : Relation}
    (hr : NoLists rows) {v : Value} (h : m.Allowed rows v) : v.mayList = false := by
  simp only [Measure.mayList, Bool.or_eq_false_iff] at hm
  obtain ⟨s, hs, -, ha⟩ := h
  exact ha.mayList hm.1.1 (Measure.inputs_mayList hm.1.2 (hr.perm hs))

/-- As `Measure.mayList`: a window function without lists. `LAG` and `LEAD`
pass a default; the value functions pass their column through. -/
def WinFn.mayList : WinFn → Bool
  | .lag _ _ v | .lead _ _ v => v.mayList
  | .agg m _ _ => m.mayList
  | _ => false

theorem WinFn.Allowed.mayList {f : WinFn} (hf : f.mayList = false) {pb pa : List Row} {x : Row}
    (hr : NoLists (pb ++ x :: pa)) {v : Value} (h : WinFn.Allowed pb x pa f v) : v.mayList = false := by
  have hcol : ∀ (o : Option Row) (d : Value) (c : Nat), d.mayList = false →
      (∀ y ∈ o, y ∈ pb ++ x :: pa) → (o.elim d (·.getD c .null)).mayList = false := by
    intro o d c hd ho
    cases o with
    | none => exact hd
    | some y => exact mayList_getD (hr y (ho y rfl)) c
  have hfr : ∀ (fr : Frame) sort, NoLists (fr.rows sort pb x pa) :=
    fun _ _ => hr.sub fun _ h => Frame.mem_rows h
  cases f with
  | agg m sort fr =>
    simp only [WinFn.mayList] at hf
    simp only [WinFn.Allowed] at h
    have hm := hf
    simp only [Measure.mayList, Bool.or_eq_false_iff] at hm
    split at h
    · exact h.mayList hm.1.1 (Measure.inputs_mayList hm.1.2 (hfr fr sort))
    · rw [h]
      exact Measure.Allowed.mayList hf (hfr fr sort) (Measure.eval_allowed m _)
  | lag c k d | lead c k d =>
    simp only [WinFn.mayList] at hf
    simp only [WinFn.Allowed] at h; rw [h]
    refine hcol _ _ _ hf fun y hy => ?_
    have := List.mem_of_getElem? hy
    simp only [List.mem_cons, List.mem_reverse] at this
    rcases this with h | h <;> simp [h]
  | firstValue c sort fr =>
    simp only [WinFn.Allowed] at h; rw [h]
    exact hcol _ _ _ rfl fun y hy => Frame.mem_rows (List.mem_of_mem_head? hy)
  | lastValue c sort fr =>
    simp only [WinFn.Allowed] at h; rw [h]
    exact hcol _ _ _ rfl fun y hy => Frame.mem_rows (List.mem_of_getLast? hy)
  | nthValue c n sort fr =>
    simp only [WinFn.Allowed] at h; rw [h]
    exact hcol _ _ _ rfl fun y hy => Frame.mem_rows (List.mem_of_getElem? hy)
  | _ =>
    simp only [WinFn.Allowed] at h; rw [h]
    simp only [WinFn.valueIn, floatRatio] <;> (try split) <;> rfl

/-! ## The plan -/

/-- **May a list or a struct occur in `r`?** The tables' kinds are `tk`, as
for `Rel.mayDouble`; a column past a table's kinds may hold anything. An
`UNNEST` of a column that is no list gives no rows. -/
def Rel.mayList (cat : Catalog) (tk : String → List Kind) : Rel → Bool
  | .read t => (fitKinds (cat t).arity (tk t)).any Kind.mayList
  | .values _ rows => rows.any (·.any Value.mayList)
  | .filter r c => r.mayList cat tk || c.mayList
  | .project r es => r.mayList cat tk || es.any Expr.mayList
  | .emit r _ | .fetch r _ _ | .orderBy r _ | .distinct r | .unnest r _ => r.mayList cat tk
  | .window r _ _ fns => r.mayList cat tk || fns.any WinFn.mayList
  | .aggregate r gs ms => r.mayList cat tk || gs.any Expr.mayList || ms.any Measure.mayList
  | .cross a b | .unionAll a b => a.mayList cat tk || b.mayList cat tk
  | .join a b _ on | .semi a b _ on => a.mayList cat tk || b.mayList cat tk || on.mayList

omit [Boxes.Ambient] in
/-- The rows of a table whose kinds are no lists hold none. -/
theorem Catalog.noLists_read {cat : Catalog} {tk : String → List Kind} (hcat : cat.WF)
    (hk : cat.HasKinds tk) {tb : String}
    (hd : (fitKinds (cat tb).arity (tk tb)).any Kind.mayList = false) : NoLists (cat tb).rows := by
  intro row hrow v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hkind := hk tb row hrow i
  rw [List.getD_eq_getElem?_getD (l := row), List.getElem?_eq_getElem hi, Option.getD_some] at hkind
  refine Value.mayList_of_hasKind hkind ?_
  simp only [List.any_eq_false] at hd
  have hmem : (tk tb).getD i .other ∈ fitKinds (cat tb).arity (tk tb) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (hcat tb row hrow ▸ hi), rfl⟩
  simpa using hd _ hmem

omit [Boxes.Ambient] in
/-- A representative of rows without lists is one of them, up to `canonV`. -/
theorem IsReps.noLists {l reps : List Row} (h : IsReps Row.canon l reps) (hl : NoLists l) :
    NoLists reps := fun x hx => by
  obtain ⟨y, hy, -, hxy | hxy⟩ := h.2.1 x hx
  · exact hxy ▸ hl y hy
  · rw [hxy]
    intro v hv
    simp only [Row.canon, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact Value.mayList_canonV (hl y hy w hw)

theorem aggAllowed_noLists {gs : List Expr} {ms : List Measure}
    (hg : gs.any Expr.mayList = false) (hm : ms.any Measure.mayList = false)
    {rows out : Relation} (hr : NoLists rows) (h : aggAllowed gs ms rows out) : NoLists out := by
  have hvs : ∀ {rows'} {vs : List Value}, NoLists rows' →
      Forall2 (fun m v => m.Allowed rows' v) ms vs → ∀ v ∈ vs, v.mayList = false :=
    fun hr' h2 v hv => by
      obtain ⟨m, hmem, hmv⟩ := Forall2.mem_right h2 hv
      simp only [List.any_eq_false, Bool.not_eq_true] at hm
      exact hmv.mayList (hm m hmem) hr'
  unfold aggAllowed at h
  split at h
  · obtain ⟨vs, rfl, h2⟩ := h
    intro row hrow v hv
    rw [List.mem_singleton.mp hrow] at hv
    exact hvs hr h2 v hv
  · obtain ⟨ks, hreps, h2⟩ := h
    have hks : NoLists ks := hreps.noLists fun row hrow v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hrow
      exact Expr.eval_mayList_list hg (hr y hy) v hv
    intro row hrow
    obtain ⟨k, hk', vs, rfl, hv⟩ := Forall2.mem_right h2 hrow
    exact NoLists.append_row (hks k hk')
      (hvs (hr.sub fun _ h => (List.mem_filter.mp h).1) hv)

theorem windowRowsA_noLists {part : List Nat} {fns : List WinFn}
    (hf : fns.any WinFn.mayList = false) :
    ∀ {before after : List Row} {out : Relation}, NoLists before → NoLists after →
      windowRowsA part fns before after out → NoLists out
  | _, [], out, _, _, h => by
    have h' : out = [] := h
    subst h'
    exact fun _ h => by simp at h
  | before, x :: after, out, hb, ha, h => by
    obtain ⟨vs, rest, rfl, h2, h3⟩ := h
    have hx : ∀ v ∈ x, v.mayList = false := ha x (List.mem_cons_self ..)
    have hpart : NoLists (before.filter (samePart part x) ++ x :: after.filter (samePart part x)) :=
      fun row hrow => by
        simp only [List.mem_append, List.mem_cons, List.mem_filter] at hrow
        rcases hrow with ⟨h, -⟩ | rfl | ⟨h, -⟩
        · exact hb row h
        · exact hx
        · exact ha row (List.mem_cons_of_mem _ h)
    have h5 := windowRowsA_noLists hf (before := before ++ [x])
      (fun row hrow => by
        rcases List.mem_append.mp hrow with h | h
        · exact hb row h
        · rw [List.mem_singleton.mp h]; exact hx)
      (fun row hrow => ha row (List.mem_cons_of_mem _ hrow)) h3
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · refine NoLists.append_row hx fun v hv => ?_
      obtain ⟨f, hmem, hfv⟩ := Forall2.mem_right h2 hv
      simp only [List.any_eq_false, Bool.not_eq_true] at hf
      exact hfv.mayList (hf f hmem) hpart
    · exact h5 row hrow

/-- **The reference's results of a plan without lists hold none.** -/
theorem Rel.noLists_of_allowed {cat : Catalog} {tk : String → List Kind} (hcat : cat.WF)
    (hk : cat.HasKinds tk) :
    ∀ {r : Rel}, r.mayList cat tk = false → ∀ {out : Relation}, r.Allowed cat out → NoLists out
  | .read _, hd, _, h => (Catalog.noLists_read hcat hk hd).perm h
  | .values _ rows, hd, _, h => NoLists.perm (fun row hrow v hv => by
      simp only [Rel.mayList, List.any_eq_false] at hd
      have := hd row hrow
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
      exact this v hv) h
  | .filter r _, hd, _, ⟨i, hi, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    exact ho ▸ (Rel.noLists_of_allowed hcat hk hd.1 hi).sub fun _ h => (List.mem_filter.mp h).1
  | .project r es, hd, _, ⟨i, hi, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    have hn := Rel.noLists_of_allowed hcat hk hd.1 hi
    subst ho
    intro row hrow
    obtain ⟨row0, h0, rfl⟩ := List.mem_map.mp hrow
    exact NoLists.append_row (hn row0 h0) (Expr.eval_mayList_list hd.2 (hn row0 h0))
  | .emit r _, hd, _, ⟨i, hi, ho⟩ => by
    have hn := Rel.noLists_of_allowed (r := r) hcat hk hd hi
    subst ho
    intro row hrow v hv
    obtain ⟨row0, h0, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    exact mayList_getD (hn row0 h0) j
  | .cross a b, hd, _, ⟨x, y, hx, hy, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    exact (NoLists.cross (Rel.noLists_of_allowed hcat hk hd.1 hx)
      (Rel.noLists_of_allowed hcat hk hd.2 hy)).perm ho
  | .unionAll a b, hd, _, ⟨x, y, hx, hy, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    have hnx := Rel.noLists_of_allowed hcat hk hd.1 hx
    have hny := Rel.noLists_of_allowed hcat hk hd.2 hy
    refine NoLists.perm (fun row hrow => ?_) ho
    rcases List.mem_append.mp hrow with h | h
    · exact hnx row h
    · exact hny row h
  | .join a b .inner _, hd, _, ⟨x, y, hx, hy, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    have hcr := NoLists.cross (Rel.noLists_of_allowed hcat hk hd.1.1 hx)
      (Rel.noLists_of_allowed hcat hk hd.1.2 hy)
    exact (hcr.sub fun _ h => (List.mem_filter.mp h).1).perm ho
  | .join a b .left on, hd, _, ⟨x, y, hx, hy, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    have hnx := Rel.noLists_of_allowed hcat hk hd.1.1 hx
    have hny := Rel.noLists_of_allowed hcat hk hd.1.2 hy
    refine NoLists.perm (fun r hr => ?_) ho
    obtain ⟨row, hrow, hr⟩ := List.mem_flatMap.mp hr
    unfold leftJoinRow at hr
    dsimp only at hr
    split at hr
    · rw [List.mem_singleton.mp hr]
      refine NoLists.append_row (hnx row hrow) fun v hv => ?_
      rw [List.eq_of_mem_replicate hv]; rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
      exact NoLists.append_row (hnx row hrow) (hny z hz)
  | .fetch r _ cnt, hd, _, ⟨i, hi, ho⟩ => by
    have hn := Rel.noLists_of_allowed (r := r) hcat hk hd hi
    subst ho
    cases cnt with
    | none => exact hn.sub fun _ h => List.mem_of_mem_drop h
    | some n => exact hn.sub fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  | .window r _ _ fns, hd, _, ⟨i, hi, s, hs, _, o, hp, hw⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    have hn := Rel.noLists_of_allowed hcat hk hd.1 hi
    exact (windowRowsA_noLists hd.2 (before := []) (fun _ h => by simp at h) (hn.perm hs) hw).perm hp
  | .semi a _ _ _, hd, _, ⟨x, y, hx, _, ho⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    exact ((Rel.noLists_of_allowed hcat hk hd.1.1 hx).sub
      fun _ h => (List.mem_filter.mp h).1).perm ho
  | .orderBy r _, hd, _, ⟨i, hi, hp, _⟩ => (Rel.noLists_of_allowed (r := r) hcat hk hd hi).perm hp
  | .distinct r, hd, _, ⟨i, hi, d, hrep, hp⟩ =>
    (hrep.noLists (Rel.noLists_of_allowed (r := r) hcat hk hd hi)).perm hp
  | .aggregate r gs ms, hd, _, ⟨i, hi, o, hp, ha⟩ => by
    simp only [Rel.mayList, Bool.or_eq_false_iff] at hd
    exact (aggAllowed_noLists hd.1.2 hd.2 (Rel.noLists_of_allowed hcat hk hd.1.1 hi) ha).perm hp
  | .unnest r c, hd, _, ⟨i, hi, ho⟩ => by
    have hn := Rel.noLists_of_allowed (r := r) hcat hk hd hi
    refine NoLists.perm (fun row hrow => ?_) ho
    obtain ⟨x, hx, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨vs, w, hget, -, -⟩ := mem_unnestRow hrow
    have := mayList_getD (hn x hx) c
    rw [hget] at this
    simp [Value.mayList] at this

/-! ## The option only lists read -/

/-- The options a plan without lists never meets: `list_null_order`, whose
scope is a list or struct argument. -/
def listOptions : List String := ["list_null_order"]

theorem listOptions_scope {o : String} (ho : o ∈ listOptions) {c : Functions.Ctor}
    {args : List Value} (ha : ∀ v ∈ args, v.mayList = false) {q : Option Nat} :
    optionScope o c args q = false := by
  simp only [listOptions, List.mem_singleton] at ho
  subst ho
  simp only [optionScope, List.any_eq_false, Bool.not_eq_true]
  exact ha

end Substrait
