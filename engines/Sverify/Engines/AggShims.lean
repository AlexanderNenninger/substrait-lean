import Sverify.Core.NoDouble
import Sverify.Engines.Transfer

/-!
# Aggregate shims written into the plan (#2539 B2, ruling 289 R3)

`Rel.aggShims t` writes the reference's value into the plan wherever the
engine's table `t` allows an aggregate a behaviour the reference does not, at
an option of `aggShimOptions` whose scope is narrow enough for a guard to
decide it. The writers then render the plan as it is.

* `empty_group_aggregates` (no values): a measure whose group reads it, where
  `t` opens it, gets a `COUNT` of the same values beside it, and the result is
  `CASE WHEN COUNT = 0 THEN NULL ELSE native END` (Polars's `sum_empty_null`).
  A window's aggregate gets the same over its frame (`shimWindow`), so a frame
  without values is NULL too.

Every guard reads only integers (a `COUNT`, `n = 0`), where no option of
`zero_sign`, `nan_equality` or `nan_order` applies, so the guard is exact under
every table (`emptyGuard_eval`).

`Rel.AllowedI.aggShims`: a result `t` allows for the rewritten plan is one
`t.refAt aggShimOptions` allows for the plan, the engine's table with the
reference's behaviour at those options, for a well-formed plan on a
well-formed catalog (a window's guard reads its columns past the input's,
`Rel.AllowedI.arity`).
-/

namespace Substrait
open Functions
variable [Boxes.Ambient]

/-- The options whose behaviours `Rel.aggShims` writes into the plan. -/
def aggShimOptions : List String := ["empty_group_aggregates"]

/-- Does `t` allow a behaviour the reference does not at the read `p`? -/
def ProfileTable.opensAt (t : ProfileTable) (p : Read) : Bool :=
  (t.allows p.1 p.2.1 p.2.2).any fun b => !(Profile.reference.table.allows p.1 p.2.1 p.2.2).contains b

/-- Does `f` read `empty_group_aggregates` where `t` opens it? -/
def AggFn.emptyOpen (t : ProfileTable) (f : AggFn) : Bool :=
  (ctorReads (.agg f)).any fun p => p.2.1 == "empty_group_aggregates" && t.opensAt p

/-- `COUNT` of the values a measure aggregates: its argument, filter and
`DISTINCT`, without its sort. -/
def Measure.counted (m : Measure) : Measure := { m with fn := .count, sort := [] }

/-- `CASE WHEN n = 0 THEN NULL ELSE v END`, of the columns `v` and `n`. -/
def emptyGuard (v n : Nat) : Expr :=
  .ifThen (.bin .eq (.field n) (.lit (.int 0))) (.lit .null) (.field v)

/-- Each measure's column of the shimmed aggregate: its own (`g + j`), or the
guard of it by its `COUNT` (`g + n + j`). -/
def shimExprs (t : ProfileTable) (g : Nat) (ms : List Measure) : List Expr :=
  ms.mapIdx fun j m => if m.fn.emptyOpen t then emptyGuard (g + j) (g + ms.length + j) else .field (g + j)

/-- The keys, then the projected measures. -/
def shimSel (g n : Nat) : List Nat := List.range g ++ (List.range n).map (g + 2 * n + ·)

/-- The aggregate with each measure's `COUNT` beside it, and each measure
read through its guard. -/
def shimAggregate (t : ProfileTable) (r : Rel) (gs : List Expr) (ms : List Measure) : Rel :=
  .emit (.project (.aggregate r gs (ms ++ ms.map Measure.counted)) (shimExprs t gs.length ms))
    (shimSel gs.length ms.length)

/-- A window function's `COUNT` beside it: an aggregate's measure counted
over the same frame; any other function as it is, whose copy is not read. -/
def WinFn.counted : WinFn → WinFn
  | .agg m sort fr => .agg m.counted sort fr
  | f => f

/-- Does the window function's aggregate read `empty_group_aggregates` where
`t` opens it? -/
def WinFn.emptyOpen (t : ProfileTable) : WinFn → Bool
  | .agg m _ _ => m.fn.emptyOpen t
  | _ => false

/-- Each window function's column, after the input's `a`: its own (`a + j`),
or the guard of it by its `COUNT` (`a + n + j`). -/
def winShimExprs (t : ProfileTable) (a : Nat) (fns : List WinFn) : List Expr :=
  fns.mapIdx fun j f => if f.emptyOpen t then emptyGuard (a + j) (a + fns.length + j) else .field (a + j)

/-- The window with each function's `COUNT` beside it, each function read
through its guard, and the input's `a` columns kept. -/
def shimWindow (t : ProfileTable) (a : Nat) (r : Rel) (part : List Nat) (sort : List SortKey)
    (fns : List WinFn) : Rel :=
  .emit (.project (.window r part sort (fns ++ fns.map WinFn.counted)) (winShimExprs t a fns))
    (shimSel a fns.length)

/-- **The plan with the aggregate shims of `t` written** (ruling 289 R3). The
catalog gives a window's input arity. -/
def Rel.aggShims (t : ProfileTable) (cat : Catalog) : Rel → Rel
  | .read tb => .read tb
  | .values n rows => .values n rows
  | .filter r c => .filter (r.aggShims t cat) c
  | .project r es => .project (r.aggShims t cat) es
  | .emit r m => .emit (r.aggShims t cat) m
  | .cross a b => .cross (a.aggShims t cat) (b.aggShims t cat)
  | .join a b ty on => .join (a.aggShims t cat) (b.aggShims t cat) ty on
  | .fetch r o c => .fetch (r.aggShims t cat) o c
  | .unionAll a b => .unionAll (a.aggShims t cat) (b.aggShims t cat)
  | .window r part sort fns =>
    if fns.any (·.emptyOpen t) then shimWindow t (r.arity cat) (r.aggShims t cat) part sort fns
    else .window (r.aggShims t cat) part sort fns
  | .semi a b anti on => .semi (a.aggShims t cat) (b.aggShims t cat) anti on
  | .orderBy r keys => .orderBy (r.aggShims t cat) keys
  | .distinct r => .distinct (r.aggShims t cat)
  | .aggregate r gs ms =>
    if ms.any (·.fn.emptyOpen t) then shimAggregate t (r.aggShims t cat) gs ms
    else .aggregate (r.aggShims t cat) gs ms
  | .unnest r c => .unnest (r.aggShims t cat) c

/-! ## The table with the reference's behaviour at the shims' options -/

section Tables
variable {t : ProfileTable}

omit [Boxes.Ambient] in
theorem ProfileTable.leAt_self (t : ProfileTable) (p : Read) : t.LeAt t p :=
  fun b hb => ⟨b, hb, by simp [behaviourLe]⟩

omit [Boxes.Ambient] in
/-- `t` is within `t.refAt os` at a read off `os`, or at one `t` does not open. -/
theorem ProfileTable.leAt_refAt {os : List String} {p : Read}
    (h : p.2.1 ∈ os → t.opensAt p = false) : t.LeAt (t.refAt os) p := by
  intro b hb
  refine ⟨b, ?_, by simp [behaviourLe]⟩
  by_cases ho : p.2.1 ∈ os
  · rw [ProfileTable.refAt_allows_of_mem ho]
    have hc := h ho
    simp only [ProfileTable.opensAt, List.any_eq_false] at hc
    simpa using hc b hb
  · rwa [ProfileTable.refAt_allows_of_not_mem ho]

omit [Boxes.Ambient] in
theorem not_mem_aggShimOptions_of_interpreted {o : String} (ho : o ∈ aggInterpreted) :
    o ∉ aggShimOptions := by
  simp only [aggInterpreted, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp [aggShimOptions]

/-- **The interpreted choices are the same** under `t.refAt aggShimOptions`:
`AggFn.AllowedChoice` reads only `aggInterpreted`. -/
theorem AggFn.allowedChoice_refAt {f : AggFn} {vs : List Value} {v : Value} :
    f.AllowedChoice t vs v → f.AllowedChoice (t.refAt aggShimOptions) vs v := by
  have hk : ∀ g o, o ∈ aggInterpreted → (t.refAt aggShimOptions).allows g o [] = t.allows g o [] :=
    fun g o ho => ProfileTable.refAt_allows_of_not_mem (not_mem_aggShimOptions_of_interpreted ho) g []
  have h₁ := hk "agg.fsum" "sum_order" (by simp [aggInterpreted])
  have h₂ := hk "agg.var" "stat_algo" (by simp [aggInterpreted])
  have h₃ := hk "agg.stat" "stat_algo" (by simp [aggInterpreted])
  have h₄ := hk "agg.quant" "quantile_interp" (by simp [aggInterpreted])
  intro h
  cases f with
  | quantile cont num scale => cases cont <;> simpa only [AggFn.AllowedChoice, h₄] using h
  | _ => simpa only [AggFn.AllowedChoice, h₁, h₂, h₃] using h

/-- A call is no extra of `t.refAt aggShimOptions` beyond `t`'s: those options
apply only to aggregates. -/
theorem CallExtra.refAt {c : Ctor} {args : List Value} (hc : ∀ f, c ≠ .agg f) :
    CallExtra t c args → CallExtra (t.refAt aggShimOptions) c args := by
  rintro ⟨r, hr, os, hos, o, ho, hi, ⟨b, hb, hn⟩, hs⟩
  have hno : o ∉ aggShimOptions := by
    intro hm
    simp only [aggShimOptions, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    cases c with
    | agg f => exact hc f rfl
    | _ => simp [optionScope] at hs
  exact ⟨r, hr, os, hos, o, ho, hi, ⟨b, by rwa [ProfileTable.refAt_allows_of_not_mem hno], hn⟩, hs⟩

theorem Impl.Within.refAt {I : Impl} (h : I.Within t) : I.Within (t.refAt aggShimOptions) :=
  ⟨fun f v => (h.1 f v).imp_right (CallExtra.refAt fun _ => Ctor.noConfusion),
    fun f v w => (h.2 f v w).imp_right (CallExtra.refAt fun _ => Ctor.noConfusion)⟩

/-- An aggregate of some values is no extra of `t.refAt aggShimOptions` beyond
`t`'s: `empty_group_aggregates`'s scope is no values. -/
theorem AggExtra.refAt_of_ne_nil {f : AggFn} {vs : List Value} (hv : vs ≠ []) :
    AggExtra t f vs → AggExtra (t.refAt aggShimOptions) f vs := by
  rintro ⟨r, hr, os, hos, o, ho, hi, ⟨b, hb, hn⟩, hs⟩
  have hno : o ∉ aggShimOptions := by
    intro hm
    simp only [aggShimOptions, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simp [optionScope, hv] at hs
  exact ⟨r, hr, os, hos, o, ho, hi, ⟨b, by rwa [ProfileTable.refAt_allows_of_not_mem hno], hn⟩, hs⟩

end Tables

/-! ## The functions whose group reads `empty_group_aggregates` -/

omit [Boxes.Ambient] in
/-- Only `SUM` and `AVG` are in a group that lists `empty_group_aggregates`. -/
theorem Functions.emptyGroup_rows : (Functions.all ++ Functions.casts).all (fun row =>
    !((groups.lookup row.group).getD []).contains "empty_group_aggregates" ||
      row.ctor == some (.agg .sum) || row.ctor == some (.agg .iavg) ||
      row.ctor == some (.agg .fsum) || row.ctor == some (.agg .avg)) = true := by
  decide +kernel

omit [Boxes.Ambient] in
theorem Functions.Ctor.eq_of_key_sums {f₀ : AggFn}
    (hf₀ : f₀ = .sum ∨ f₀ = .iavg ∨ f₀ = .fsum ∨ f₀ = .avg) {c : Ctor}
    (h : Ctor.agg f₀ = c.key) : c = .agg f₀ := by
  rcases hf₀ with rfl | rfl | rfl | rfl <;>
  · cases c with
    | agg f =>
      cases f with
      | bit b => cases b <;> simp [Ctor.key] at h
      | concat _ => simp [Ctor.key] at h
      | quantile _ _ _ => simp [Ctor.key] at h
      | _ => first | rfl | (simp only [Ctor.key, Ctor.agg.injEq] at h; exact absurd h AggFn.noConfusion)
    | _ => simp [Ctor.key] at h

omit [Boxes.Ambient] in
/-- **An aggregate that reads `empty_group_aggregates` is a `SUM` or an `AVG`.** -/
theorem AggFn.sums_of_emptyOpen {t : ProfileTable} {f : AggFn} (h : f.emptyOpen t = true) :
    f = .sum ∨ f = .iavg ∨ f = .fsum ∨ f = .avg := by
  simp only [AggFn.emptyOpen, ctorReads, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  split at h
  · rename_i row hrow
    obtain ⟨p, hp, ho, -⟩ := h
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨o, ⟨hmem, -⟩, rfl⟩ := hp
    have hm := List.mem_of_find?_eq_some hrow
    have hc := List.find?_some hrow
    have hf := List.all_eq_true.mp Functions.emptyGroup_rows row hm
    have hl : ((groups.lookup row.group).getD []).contains "empty_group_aggregates" = true := by
      simpa [List.contains_iff_mem, ← ho] using hmem
    simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hf hc
    rcases hf with ((hf | hf) | hf) | hf <;> rw [hf] at hc <;> simp only [Option.some.injEq] at hc
    · exact .inl (Ctor.agg.inj (Ctor.eq_of_key_sums (.inl rfl) hc))
    · exact .inr (.inl (Ctor.agg.inj (Ctor.eq_of_key_sums (.inr (.inl rfl)) hc)))
    · exact .inr (.inr (.inl (Ctor.agg.inj (Ctor.eq_of_key_sums (.inr (.inr (.inl rfl))) hc))))
    · exact .inr (.inr (.inr (Ctor.agg.inj (Ctor.eq_of_key_sums (.inr (.inr (.inr rfl))) hc))))
  · simp at h

/-! ## The guard -/

theorem eq_int_reads (n : Int) {o : String} (ho : o ∈ ["nan_equality", "nan_order", "zero_sign"]) :
    optionScope o (.bin .eq) [.int n, .int 0] = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;>
    simp [optionScope, Value.anyNaN, Value.hasNaN, Value.anyZero, Value.hasZero, BinFn.apply,
      Ctor.result, zeroSignReads]

omit [Boxes.Ambient] in
theorem rowOf_eq_group : (rowOf (.bin .eq)).map (·.group) = some "cmp" := by decide +kernel

/-- **`n = 0` of integers is exact** under every table: no option of `cmp`
applies to integers. -/
theorem Impl.Within.eq_int {t : ProfileTable} {I : Impl} (hI : I.Within t) (n : Int) :
    I.bin .eq (.int n) (.int 0) = .bool (n == 0) := by
  rcases hI.2 .eq (.int n) (.int 0) with h | ⟨r, hr, os, hos, o, ho, -, -, hs⟩
  · rw [h]; rfl
  · have hg : r.group = "cmp" := by simpa [hr] using rowOf_eq_group
    have hl : groups.lookup "cmp" = some ["nan_equality", "nan_order", "zero_sign"] := rfl
    rw [hg, hl, Option.some.injEq] at hos
    subst hos
    simp [eq_int_reads n ho] at hs

theorem emptyGuard_eval {t : ProfileTable} {I : Impl} (hI : I.Within t) {row : Row} {v n : Nat}
    {k : Int} (hn : row.getD n .null = .int k) :
    (emptyGuard v n).eval row I = if k = 0 then .null else row.getD v .null := by
  simp only [emptyGuard, Expr.eval, hn, hI.eq_int k]
  by_cases hk : k = 0 <;> simp [hk, Value.isTrue]


/-! ## Lists -/

section Lists
variable {α β : Type}

omit [Boxes.Ambient] in
theorem forall2_iff_getElem {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    Forall2 R l l' ↔ ∃ h : l.length = l'.length, ∀ i (hi : i < l.length), R l[i] (l'[i]'(h ▸ hi))
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, fun _ => .nil⟩
  | [], _ :: _ => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨h, -⟩; simp at h
  | _ :: _, [] => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨h, -⟩; simp at h
  | a :: l, b :: l' => by
    constructor
    · rintro (_ | ⟨hab, ht⟩)
      obtain ⟨hl, hi⟩ := forall2_iff_getElem.mp ht
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => exact hab
      | succ i => exact hi i (by simpa using hi')
    · rintro ⟨hl, hi⟩
      exact .cons (hi 0 (by simp)) (forall2_iff_getElem.mpr
        ⟨by simpa using hl, fun i h => hi (i + 1) (by simpa using h)⟩)

omit [Boxes.Ambient] in
theorem Forall2.append_inv {R : α → β → Prop} : ∀ {a b : List α} {vs : List β},
    Forall2 R (a ++ b) vs → ∃ v₁ v₂, vs = v₁ ++ v₂ ∧ Forall2 R a v₁ ∧ Forall2 R b v₂
  | [], _, vs, h => ⟨[], vs, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hab ht =>
    let ⟨v₁, v₂, he, h₁, h₂⟩ := Forall2.append_inv ht
    ⟨_ :: v₁, v₂, by rw [he]; rfl, .cons hab h₁, h₂⟩

omit [Boxes.Ambient] in
theorem Forall2.map_right_mem {R : α → β → Prop} {S : α → β → Prop} {F : β → β} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b → S a (F b)) → Forall2 R l l' →
      Forall2 S l (l'.map F)
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab ht => .cons (h _ (List.mem_cons_self ..) _ hab)
      (Forall2.map_right_mem (fun a ha => h a (List.mem_cons_of_mem _ ha)) ht)

omit [Boxes.Ambient] in
theorem Forall2.map_right {R : α → β → Prop} {S : α → β → Prop} {F : β → β}
    (h : ∀ a b, R a b → S a (F b)) : ∀ {l : List α} {l' : List β}, Forall2 R l l' → Forall2 S l (l'.map F)
  | _, _, .nil => .nil
  | _, _, .cons hab ht => .cons (h _ _ hab) (Forall2.map_right h ht)

end Lists

/-! ## One aggregate -/

omit [Boxes.Ambient] in
theorem Expr.ctors_not_agg : ∀ {e : Expr} {c : Ctor}, c ∈ e.ctors → ∀ f, c ≠ .agg f
  | .lit _, _, h, _, _ | .field _, _, h, _, _ => by simp [Expr.ctors] at h
  | .un _ a, _, h, f, he => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Ctor.noConfusion he
    · exact Expr.ctors_not_agg h f he
  | .bin _ a b, _, h, f, he => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Ctor.noConfusion he
    · rcases List.mem_append.mp h with h | h
      · exact Expr.ctors_not_agg h f he
      · exact Expr.ctors_not_agg h f he
  | .ifThen c a b, _, h, f, he => by
    simp only [Expr.ctors, List.mem_append] at h
    rcases h with (h | h) | h <;> exact Expr.ctors_not_agg h f he
  | .hof _ l b, _, h, f, he => by
    simp only [Expr.ctors, List.mem_append] at h
    rcases h with h | h <;> exact Expr.ctors_not_agg h f he

omit [Boxes.Ambient] in
/-- A read of `empty_group_aggregates` is an aggregate's. -/
theorem ctorReads_empty {c : Ctor} {p : Read} (hp : p ∈ ctorReads c)
    (ho : p.2.1 = "empty_group_aggregates") : ∃ f, c = .agg f := by
  unfold ctorReads at hp
  split at hp
  · simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨o, ⟨-, ha⟩, rfl⟩ := hp
    simp only at ho
    subst ho
    cases c with
    | agg f => exact ⟨f, rfl⟩
    | _ => simp [optionApplies] at ha
  · simp at hp

omit [Boxes.Ambient] in
theorem Expr.reads_not_empty {e : Expr} {p : Read} (hp : p ∈ e.reads) :
    p.2.1 ≠ "empty_group_aggregates" := by
  intro ho
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨f, rfl⟩ := ctorReads_empty hp ho
  exact Expr.ctors_not_agg hc f rfl

omit [Boxes.Ambient] in
theorem sortReads_not_shim {keys : List SortKey} {p : Read} (hp : p ∈ sortReads keys) :
    p.2.1 ∉ aggShimOptions := by
  simp only [sortReads, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨k, -, rfl⟩ | hp
  · simp [aggShimOptions]
  · split at hp
    · simp only [List.mem_singleton] at hp; subst hp; simp [aggShimOptions]
    · simp at hp

omit [Boxes.Ambient] in
/-- A function's read of `empty_group_aggregates` is its group's. -/
theorem AggFn.reads_empty {f : AggFn} {p : Read} (hp : p ∈ f.reads)
    (ho : p.2.1 = "empty_group_aggregates") : p ∈ ctorReads (.agg f) := by
  simp only [AggFn.reads, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hp
  · exfalso
    cases f with
    | quantile cont _ _ => cases cont <;> simp_all
    | _ => simp_all

omit [Boxes.Ambient] in
/-- **A measure whose function `t` does not open there is within `t.refAt`**
at every read: its only read of `empty_group_aggregates` is its function's. -/
theorem Measure.leAt_refAt {t : ProfileTable} {m : Measure} (hm : m.fn.emptyOpen t = false) :
    ∀ p ∈ m.reads, t.LeAt (t.refAt aggShimOptions) p := by
  intro p hp
  refine ProfileTable.leAt_refAt fun ho => ?_
  simp only [aggShimOptions, List.mem_singleton] at ho
  simp only [Measure.reads, List.mem_append] at hp
  rcases hp with (hp | hp) | hp | hp
  · exact absurd ho (Expr.reads_not_empty hp)
  · cases hf : m.filter with
    | none => simp [hf] at hp
    | some c => simp only [hf, Option.map_some, Option.getD_some] at hp; exact absurd ho (Expr.reads_not_empty hp)
  · simp only [AggFn.emptyOpen, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and,
      Bool.not_eq_true] at hm
    exact hm p (AggFn.reads_empty hp ho) ho
  · simp only [Measure.sortReads] at hp
    split at hp
    · exact absurd (by simp [aggShimOptions, ho]) (sortReads_not_shim hp)
    · simp at hp

theorem Measure.inputs_perm' (m : Measure) {xs ys : Relation} (I : Impl) (h : xs.Perm ys) :
    (m.inputs xs I).Perm (m.inputs ys I) := by
  have hk : (m.kept xs I).Perm (m.kept ys I) := by
    unfold Measure.kept; split
    · exact h
    · exact h.filter _
  unfold Measure.inputs
  split
  · exact canonReps_perm Value.leRaw_rawOrder ((hk.map _).filter _)
  · exact (hk.map _).filter _

/-- A `COUNT` is exact under every table: its group has no option. -/
theorem Measure.counted_allowedP {t : ProfileTable} {I : Impl} {m : Measure} {rows : Relation}
    {v : Value} (h : m.counted.AllowedP t I rows v) :
    ∃ s, s.Perm rows ∧ v = .int (m.inputs s I).length := by
  obtain ⟨s, hs, -, hf | ⟨r, hr, os, hos, o, ho, -⟩⟩ := h
  · refine ⟨s, hs, ?_⟩
    rcases hf with hf | ⟨hc, -⟩
    · exact hf
    · simp [AggFn.classPick, Measure.counted] at hc
  · have hr' : rowOf (.agg .count) = some r := by simpa [Measure.counted] using hr
    have hg : r.group = "agg.plain" := by
      have : (rowOf (.agg .count)).map (·.group) = some "agg.plain" := by decide +kernel
      simpa [hr'] using this
    have hl : groups.lookup "agg.plain" = some [] := rfl
    rw [hg, hl, Option.some.injEq] at hos
    subst hos
    simp at ho

omit [Boxes.Ambient] in
theorem Measure.sortsP_refAt {t : ProfileTable} {m : Measure} {s : Relation}
    (h : m.fn.sorts = true → NullsSortedP t m.sort s) :
    m.fn.sorts = true → NullsSortedP (t.refAt aggShimOptions) m.sort s :=
  fun hm => NullsSortedP.monoOn (fun _ hp => ProfileTable.leAt_refAt fun ho =>
    absurd ho (sortReads_not_shim hp)) (h hm)

/-- **One shimmed measure**: its native value `a` and its `COUNT`'s `b`, as
`t` allows them, give through the guard a value `t.refAt` allows. -/
theorem Measure.shim_allowedP {t : ProfileTable} {I : Impl} {m : Measure} {rows : Relation}
    {a b : Value} (hm : m.fn.emptyOpen t = true) (ha : m.AllowedP t I rows a)
    (hb : m.counted.AllowedP t I rows b) :
    ∃ k : Int, b = .int k ∧ m.AllowedP (t.refAt aggShimOptions) I rows (if k = 0 then .null else a) := by
  obtain ⟨s', hs', rfl⟩ := Measure.counted_allowedP hb
  obtain ⟨s, hs, hsort, hf⟩ := ha
  refine ⟨_, rfl, ?_⟩
  have hp := m.inputs_perm' I (hs.trans hs'.symm)
  by_cases hv : m.inputs s I = []
  · have hn : (m.inputs s' I).length = 0 := by rw [← hp.length_eq, hv]; rfl
    simp only [hn]
    refine ⟨s, hs, Measure.sortsP_refAt hsort, .inl ?_⟩
    rw [hv]
    rcases AggFn.sums_of_emptyOpen hm with he | he | he | he <;> rw [he] <;>
      simp [AggFn.AllowedChoice, AggFn.Picks, AggFn.apply]
  · have hn : ((m.inputs s' I).length : Int) ≠ 0 := by
      have : 0 < (m.inputs s I).length := by
        cases h : m.inputs s I with
        | nil => exact absurd h hv
        | cons _ _ => simp
      rw [hp.length_eq] at this
      omega
    simp only [hn, ↓reduceIte]
    exact ⟨s, hs, Measure.sortsP_refAt hsort,
      hf.imp AggFn.allowedChoice_refAt (AggExtra.refAt_of_ne_nil hv)⟩

omit [Boxes.Ambient] in
theorem getD_mid {k a b : List Value} {j : Nat} (hj : j < a.length) :
    (k ++ (a ++ b)).getD (k.length + j) .null = a[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj]

omit [Boxes.Ambient] in
theorem getD_right {k a b : List Value} {j : Nat} (hj : j < b.length) :
    (k ++ (a ++ b)).getD (k.length + a.length + j) .null = b[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, Nat.add_assoc,
    List.getElem?_eq_getElem hj]

/-- **The projected measures** are ones `t.refAt` allows: each shimmed one
through its guard (`Measure.shim_allowedP`), each other one as it is. -/
theorem shimExprs_allowedP {t : ProfileTable} {I : Impl} (hI : I.Within t) {ms : List Measure}
    {rows : Relation} {a b : List Value} (k : List Value)
    (ha : Forall2 (fun m v => m.AllowedP t I rows v) ms a)
    (hb : Forall2 (fun m v => m.AllowedP t I rows v) (ms.map Measure.counted) b) :
    Forall2 (fun m v => m.AllowedP (t.refAt aggShimOptions) I rows v) ms
      ((shimExprs t k.length ms).map (·.eval (k ++ (a ++ b)) I)) := by
  obtain ⟨hla, ha⟩ := forall2_iff_getElem.mp ha
  obtain ⟨hlb, hb⟩ := forall2_iff_getElem.mp hb
  simp only [List.length_map] at hlb
  refine forall2_iff_getElem.mpr ⟨by simp [shimExprs], fun j hj => ?_⟩
  have hbj := hb j (by simpa using hj)
  simp only [List.getElem_map] at hbj
  simp only [shimExprs, List.getElem_map, List.getElem_mapIdx]
  split
  · rename_i hm
    obtain ⟨c, hc, hv⟩ := Measure.shim_allowedP hm (ha j hj) hbj
    have hn : (k ++ (a ++ b)).getD (k.length + ms.length + j) .null = .int c := by
      rw [hla, getD_right (by omega), hc]
    rw [emptyGuard_eval hI hn, getD_mid (by omega)]
    exact hv
  · rename_i hm
    simp only [Expr.eval, getD_mid (by omega : j < a.length)]
    exact Measure.AllowedP.monoOn (Measure.leAt_refAt (by simpa using hm)) (ha j hj)

omit [Boxes.Ambient] in
/-- **The emitted row** is the keys and the projected measures. -/
theorem shimSel_row {k rest evs : List Value} {n : Nat} (hr : rest.length = 2 * n)
    (he : evs.length = n) :
    (shimSel k.length n).map (fun i => (k ++ rest ++ evs).getD i .null) = k ++ evs := by
  apply List.ext_getElem
  · simp [shimSel, he]
  · intro i h₁ h₂
    simp only [shimSel, List.getElem_map, List.getElem_append, List.length_range, List.getElem_range]
    split
    · rename_i hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
    · rename_i hi
      have hl : (k ++ rest).length ≤ k.length + 2 * n + (i - k.length) := by simp [hr]
      have hj : k.length + 2 * n + (i - k.length) - (k ++ rest).length = i - k.length := by
        simp only [List.length_append, hr]; omega
      have hb : i - k.length < evs.length := by simp [shimSel] at h₁; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl, hj, List.getElem?_eq_getElem hb,
        Option.getD_some]

/-- The row of a shimmed aggregate, read back: the keys and the measures
`t.refAt` allows. -/
theorem shim_row {t : ProfileTable} {I : Impl} (hI : I.Within t) {ms : List Measure}
    {rows : Relation} {k vs : List Value}
    (hv : Forall2 (fun m v => m.AllowedP t I rows v) (ms ++ ms.map Measure.counted) vs) :
    ∃ evs, (shimSel k.length ms.length).map
        ((k ++ vs ++ (shimExprs t k.length ms).map (·.eval (k ++ vs) I)).getD · .null) = k ++ evs ∧
      Forall2 (fun m v => m.AllowedP (t.refAt aggShimOptions) I rows v) ms evs := by
  obtain ⟨a, b, rfl, ha, hb⟩ := Forall2.append_inv hv
  have hla := ha.length_eq
  have hlb := hb.length_eq
  simp only [List.length_map] at hlb
  refine ⟨_, shimSel_row (by simp; omega) (by simp [shimExprs]), shimExprs_allowedP hI k ha hb⟩

/-- **One shimmed aggregate**: a result `t` allows for it, from an input
`i`, read back through its projection, is one `t.refAt` allows for the
aggregate. -/
theorem shimAggregate_allowedP {t : ProfileTable} {I : Impl} (hI : I.Within t) {gs : List Expr}
    {ms : List Measure} {i o : Relation}
    (h : aggAllowedP t I gs (ms ++ ms.map Measure.counted) i o) :
    aggAllowedP (t.refAt aggShimOptions) I gs ms i
      (o.map fun row => (shimSel gs.length ms.length).map
        ((row ++ (shimExprs t gs.length ms).map (·.eval row I)).getD · .null)) := by
  by_cases hg : gs.isEmpty = true
  · simp only [aggAllowedP, hg, ↓reduceIte] at h ⊢
    obtain ⟨vs, rfl, hv⟩ := h
    have hg' : gs = [] := List.isEmpty_iff.mp hg
    obtain ⟨evs, he, hevs⟩ := shim_row (k := []) hI hv
    refine ⟨evs, ?_, hevs⟩
    subst hg'
    simpa using he
  · simp only [aggAllowedP, hg, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨ks, hks, h⟩ := h
    refine ⟨ks, hks, Forall2.map_right_mem (fun k hk row ⟨vs, hrow, hv⟩ => ?_) h⟩
    subst hrow
    have hl : k.length = gs.length := by
      obtain ⟨y, hy, -, he⟩ := hks.2.1 k hk
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      rcases he with rfl | rfl <;> simp [groupKey, Row.canon]
    obtain ⟨evs, he, hevs⟩ := shim_row (k := k) hI hv
    rw [hl] at he
    exact ⟨evs, he, hevs⟩

/-! ## Rows' lengths -/

omit [Boxes.Ambient] in
theorem windowRowsWith_mem {A : List Row → Row → List Row → WinFn → Value → Prop}
    {part : List Nat} {fns : List WinFn} :
    ∀ {before s : List Row} {out : Relation}, windowRowsWith A part fns before s out →
      ∀ row ∈ out, ∃ x ∈ s, ∃ vs, row = x ++ vs ∧ vs.length = fns.length
  | _, [], _, h, row, hr => by simp only [windowRowsWith] at h; subst h; simp at hr
  | _, x :: _, _, ⟨vs, _, rfl, hv, hr⟩, row, hrow => by
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact ⟨x, List.mem_cons_self .., vs, rfl, hv.length_eq.symm⟩
    · obtain ⟨y, hy, ws, rfl, hl⟩ := windowRowsWith_mem hr row hrow
      exact ⟨y, List.mem_cons_of_mem _ hy, ws, rfl, hl⟩

theorem aggAllowedP_mem {t : ProfileTable} {I : Impl} {gs : List Expr} {ms : List Measure}
    {i o : Relation} (h : aggAllowedP t I gs ms i o) :
    ∀ row ∈ o, row.length = gs.length + ms.length := by
  intro row hrow
  by_cases hg : gs.isEmpty = true
  · simp only [aggAllowedP, hg, ↓reduceIte] at h
    obtain ⟨vs, rfl, hv⟩ := h
    simp only [List.mem_singleton] at hrow
    subst hrow
    simp [List.isEmpty_iff.mp hg, hv.length_eq]
  · simp only [aggAllowedP, hg, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ks, hks, h⟩ := h
    obtain ⟨k, hk, vs, rfl, hv⟩ := Forall2.mem_right h hrow
    obtain ⟨y, hy, -, he⟩ := hks.2.1 k hk
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    rcases he with rfl | rfl <;> simp [groupKey, Row.canon, hv.length_eq]

/-- **Every row `t` allows for a well-formed plan has its arity**, as
`Rel.eval_arity` for the reference's. -/
theorem Rel.AllowedI.arity {t : ProfileTable} {I : Impl} {cat : Catalog} (hcat : cat.WF) :
    ∀ {r : Rel}, r.WF cat → ∀ {out : Relation}, r.AllowedI t I cat out →
      ∀ row ∈ out, row.length = r.arity cat
  | .read tb, _, _, ho, row, h => hcat tb row (ho.mem_iff.mp h)
  | .values _ _, hwf, _, ho, row, h => hwf row (ho.mem_iff.mp h)
  | .filter r _, hwf, _, ⟨i, hi, ho⟩, row, h => by
    subst ho
    exact Rel.AllowedI.arity hcat (r := r) hwf.1 hi row (List.mem_filter.mp h).1
  | .project r _, hwf, _, ⟨i, hi, ho⟩, row, h => by
    subst ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    simp [Rel.arity, Rel.AllowedI.arity hcat (r := r) hwf.1 hi x hx]
  | .emit _ _, _, _, ⟨_, _, ho⟩, row, h => by
    subst ho
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    simp [Rel.arity]
  | .cross a b, hwf, _, ⟨x, y, hx, hy, ho⟩, row, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp (ho.mem_iff.mp h)
    simp [Rel.arity, Rel.AllowedI.arity hcat (r := a) hwf.1 hx u hu,
      Rel.AllowedI.arity hcat (r := b) hwf.2 hy v hv]
  | .join a b .inner _, hwf, _, ⟨x, y, hx, hy, ho⟩, row, h => by
    have h' := ho.mem_iff.mp h
    simp only [List.mem_filter, mem_crossRows] at h'
    obtain ⟨⟨u, hu, v, hv, rfl⟩, -⟩ := h'
    simp [Rel.arity, Rel.AllowedI.arity hcat (r := a) hwf.1 hx u hu,
      Rel.AllowedI.arity hcat (r := b) hwf.2.1 hy v hv]
  | .join a b .left _, hwf, _, ⟨x, y, hx, hy, ho⟩, row, h => by
    have h' := ho.mem_iff.mp h
    simp only [List.mem_flatMap] at h'
    obtain ⟨u, hu, h'⟩ := h'
    have hul := Rel.AllowedI.arity hcat (r := a) hwf.1 hx u hu
    unfold leftJoinRow at h'
    simp only [] at h'
    split at h'
    · simp only [List.mem_singleton] at h'
      subst h'
      simp [Rel.arity, hul]
    · simp only [List.mem_filter, List.mem_map] at h'
      obtain ⟨⟨v, hv, rfl⟩, _⟩ := h'
      simp [Rel.arity, hul, Rel.AllowedI.arity hcat (r := b) hwf.2.1 hy v hv]
  | .fetch r _ cnt, hwf, _, ⟨i, hi, ho⟩, row, h => by
    subst ho
    have := Rel.AllowedI.arity hcat (r := r) hwf hi
    cases cnt with
    | none => exact this row (List.mem_of_mem_drop h)
    | some n => exact this row (List.mem_of_mem_drop (List.mem_of_mem_take h))
  | .unionAll a b, hwf, _, ⟨x, y, hx, hy, ho⟩, row, h => by
    rcases List.mem_append.mp (ho.mem_iff.mp h) with h | h
    · exact Rel.AllowedI.arity hcat (r := a) hwf.1 hx row h
    · simp only [Rel.arity, hwf.2.2]; exact Rel.AllowedI.arity hcat (r := b) hwf.2.1 hy row h
  | .window r _ _ fns, hwf, _, ⟨i, hi, s, hs, _, o, hp, ho⟩, row, h => by
    obtain ⟨x, hx, vs, rfl, hl⟩ := windowRowsWith_mem ho row (hp.mem_iff.mp h)
    simp [Rel.arity, hl, Rel.AllowedI.arity hcat (r := r) hwf.1 hi x (hs.mem_iff.mp hx)]
  | .semi a _ _ _, hwf, _, ⟨x, y, hx, _, ho⟩, row, h =>
    Rel.AllowedI.arity hcat (r := a) hwf.1 hx row (List.mem_filter.mp (ho.mem_iff.mp h)).1
  | .orderBy r _, hwf, _, ⟨i, hi, hp, _⟩, row, h =>
    Rel.AllowedI.arity hcat (r := r) hwf.1 hi row (hp.mem_iff.mp h)
  | .distinct r, hwf, _, ⟨i, hi, d, hd, hp⟩, row, h => by
    obtain ⟨y, hy, -, he⟩ := hd.2.1 row (hp.mem_iff.mp h)
    have := Rel.AllowedI.arity hcat (r := r) hwf hi y hy
    simp only [Rel.arity]
    rcases he with rfl | rfl
    · exact this
    · simpa [Row.canon] using this
  | .aggregate _ _ _, _, _, ⟨_, _, o, hp, ha⟩, row, h => by
    simpa [Rel.arity] using aggAllowedP_mem ha row (hp.mem_iff.mp h)
  | .unnest r _, hwf, _, ⟨i, hi, ho⟩, row, h => by
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp (ho.mem_iff.mp h)
    obtain ⟨_, _, _, _, rfl⟩ := mem_unnestRow h
    simp [Rel.arity, Rel.AllowedI.arity hcat (r := r) hwf.1 hi x hx]

/-! ## Windows -/

omit [Boxes.Ambient] in
theorem AggFn.sorts_of_emptyOpen {t : ProfileTable} {f : AggFn} (h : f.emptyOpen t = true) :
    f.sorts = false ∧ f.orderFree = true := by
  rcases AggFn.sums_of_emptyOpen h with rfl | rfl | rfl | rfl <;> decide

/-- A shimmed measure of no values is the reference's NULL. -/
theorem Measure.allowedP_null {t : ProfileTable} {I : Impl} {m : Measure} {rows s : Relation}
    (hm : m.fn.emptyOpen t = true) (hs : s.Perm rows) (hv : m.inputs s I = []) :
    m.AllowedP (t.refAt aggShimOptions) I rows .null := by
  refine ⟨s, hs, fun hso => absurd hso (by simp [(AggFn.sorts_of_emptyOpen hm).1]), .inl ?_⟩
  rw [hv]
  rcases AggFn.sums_of_emptyOpen hm with he | he | he | he <;> rw [he] <;>
    simp [AggFn.AllowedChoice, AggFn.Picks, AggFn.apply]

omit [Boxes.Ambient] in
theorem WinFn.leAt_refAt {t : ProfileTable} {f : WinFn} (hf : f.emptyOpen t = false) :
    ∀ p ∈ f.reads, t.LeAt (t.refAt aggShimOptions) p := by
  cases f with
  | agg m _ _ =>
    intro p hp
    simp only [WinFn.reads, List.mem_append] at hp
    rcases hp with hp | hp
    · exact Measure.leAt_refAt hf p hp
    · refine ProfileTable.leAt_refAt fun ho => ?_
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [aggShimOptions] at ho
      · simp at hp
  | _ => intro p hp; simp [WinFn.reads] at hp

/-- **One shimmed window function**: its native value `a` and its `COUNT`'s
`b` over the frame, as `t` allows them, give through the guard a value
`t.refAt` allows. A double sum `t` lets the engine keep sliding stays one. -/
theorem WinFn.shim_allowedP {t : ProfileTable} {pb : List Row} {x : Row} {pa : List Row}
    {f : WinFn} {a b : Value} (hf : f.emptyOpen t = true) (ha : WinFn.AllowedP t pb x pa f a)
    (hb : WinFn.AllowedP t pb x pa f.counted b) :
    ∃ k : Int, b = .int k ∧
      WinFn.AllowedP (t.refAt aggShimOptions) pb x pa f (if k = 0 then .null else a) := by
  cases f with
  | agg m sort fr =>
    have hof := (AggFn.sorts_of_emptyOpen (t := t) hf).2
    simp only [WinFn.AllowedP, WinFn.counted, Measure.orderFree, hof, ↓reduceIte] at ha hb ⊢
    have hb : m.counted.AllowedP t Impl.lean (fr.rows sort pb x pa) b := hb.resolve_right
      (fun ⟨h, _⟩ => by rcases h with h | h <;> simp [Measure.counted] at h)
    rcases ha with ha | hsl
    · obtain ⟨k, hk, hv⟩ := Measure.shim_allowedP hf ha hb
      exact ⟨k, hk, .inl hv⟩
    · obtain ⟨s', hs', rfl⟩ := Measure.counted_allowedP hb
      refine ⟨_, rfl, ?_⟩
      split
      · rename_i h0
        exact .inl (Measure.allowedP_null hf hs' (List.eq_nil_of_length_eq_zero (by omega)))
      · exact .inr ⟨hsl.1, by
          rw [ProfileTable.refAt_allows_of_not_mem (by simp [aggShimOptions])]; exact hsl.2⟩
  | _ => simp [WinFn.emptyOpen] at hf

/-- The projected window functions are ones `t.refAt` allows. -/
theorem winShimExprs_allowedP {t : ProfileTable} {I : Impl} (hI : I.Within t) {fns : List WinFn}
    {pb : List Row} {x : Row} {pa : List Row} {a b : List Value}
    (ha : Forall2 (fun f v => WinFn.AllowedP t pb x pa f v) fns a)
    (hb : Forall2 (fun f v => WinFn.AllowedP t pb x pa f v) (fns.map WinFn.counted) b) :
    Forall2 (fun f v => WinFn.AllowedP (t.refAt aggShimOptions) pb x pa f v) fns
      ((winShimExprs t x.length fns).map (·.eval (x ++ (a ++ b)) I)) := by
  obtain ⟨hla, ha⟩ := forall2_iff_getElem.mp ha
  obtain ⟨hlb, hb⟩ := forall2_iff_getElem.mp hb
  simp only [List.length_map] at hlb
  refine forall2_iff_getElem.mpr ⟨by simp [winShimExprs], fun j hj => ?_⟩
  have hbj := hb j (by simpa using hj)
  simp only [List.getElem_map] at hbj
  simp only [winShimExprs, List.getElem_map, List.getElem_mapIdx]
  split
  · rename_i hf
    obtain ⟨c, hc, hv⟩ := WinFn.shim_allowedP hf (ha j hj) hbj
    have hn : (x ++ (a ++ b)).getD (x.length + fns.length + j) .null = .int c := by
      rw [hla, getD_right (by omega), hc]
    rw [emptyGuard_eval hI hn, getD_mid (by omega)]
    exact hv
  · rename_i hf
    simp only [Expr.eval, getD_mid (by omega : j < a.length)]
    exact WinFn.AllowedP.monoOn (WinFn.leAt_refAt (by simpa using hf)) (ha j hj)

/-- **A shimmed window's rows**, read back through its projection, are ones
`t.refAt` allows for the window, on an input whose rows have `n` columns. -/
theorem shimWindow_rows {t : ProfileTable} {I : Impl} (hI : I.Within t) {part : List Nat}
    {fns : List WinFn} {n : Nat} :
    ∀ {before s : List Row} {out : Relation}, (∀ x ∈ s, x.length = n) →
      windowRowsP t part (fns ++ fns.map WinFn.counted) before s out →
      windowRowsP (t.refAt aggShimOptions) part fns before s
        (out.map fun row => (shimSel n fns.length).map
          ((row ++ (winShimExprs t n fns).map (·.eval row I)).getD · .null))
  | _, [], _, _, h => by simp only [windowRowsP, windowRowsWith] at h ⊢; simp [h]
  | before, x :: after, _, hl, ⟨vs, rest, rfl, hv, hr⟩ => by
    obtain ⟨a, b, rfl, ha, hb⟩ := Forall2.append_inv hv
    have hla := ha.length_eq
    have hlb := hb.length_eq
    simp only [List.length_map] at hlb
    have hx : x.length = n := hl x (List.mem_cons_self ..)
    subst hx
    have he := shimSel_row (k := x) (rest := a ++ b) (n := fns.length)
      (evs := (winShimExprs t x.length fns).map (·.eval (x ++ (a ++ b)) I))
      (by simp; omega) (by simp [winShimExprs])
    refine ⟨(winShimExprs t x.length fns).map (·.eval (x ++ (a ++ b)) I), _, ?_,
      winShimExprs_allowedP hI ha hb,
      shimWindow_rows hI (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr⟩
    simp only [List.map_cons, List.cons.injEq, and_true]
    exact he

/-! ## The plan -/

omit [Boxes.Ambient] in
theorem Rel.arity_aggShims (t : ProfileTable) (cat : Catalog) :
    ∀ r : Rel, (r.aggShims t cat).arity cat = r.arity cat
  | .read _ | .values _ _ => rfl
  | .filter r _ | .fetch r _ _ | .orderBy r _ | .distinct r | .unnest r _ =>
    Rel.arity_aggShims t cat r
  | .project r _ => by
    simp only [Rel.aggShims, Rel.arity, Rel.arity_aggShims t cat r]
  | .window r _ _ _ => by
    simp only [Rel.aggShims]
    split <;> simp [shimWindow, Rel.arity, shimSel, Rel.arity_aggShims t cat r]
  | .emit _ _ => rfl
  | .cross a b | .join a b _ _ => by
    simp only [Rel.aggShims, Rel.arity, Rel.arity_aggShims t cat a, Rel.arity_aggShims t cat b]
  | .unionAll a _ | .semi a _ _ _ => Rel.arity_aggShims t cat a
  | .aggregate _ gs ms => by
    simp only [Rel.aggShims]
    split <;> simp [shimAggregate, Rel.arity, shimSel]

omit [Boxes.Ambient] in
theorem sortReads_leAt {t : ProfileTable} {keys : List SortKey} :
    ∀ p ∈ sortReads keys, t.LeAt (t.refAt aggShimOptions) p :=
  fun _ hp => ProfileTable.leAt_refAt fun ho => absurd ho (sortReads_not_shim hp)

/-- **The aggregate shims are sound** (ruling 289 R3): a result `t` allows for
the rewritten plan, with functions `t` allows, is one `t.refAt aggShimOptions`
allows for the plan, for a well-formed plan on a well-formed catalog. -/
theorem Rel.AllowedI.aggShims {t : ProfileTable} {I : Impl} (hI : I.Within t) {cat : Catalog}
    (hcat : cat.WF) :
    ∀ {r : Rel}, r.WF cat → ∀ {out : Relation},
      (r.aggShims t cat).AllowedI t I cat out → r.AllowedI (t.refAt aggShimOptions) I cat out
  | .read _, _, _, ho | .values _ _, _, _, ho => ho
  | .filter r _, hw, _, ⟨i, hi, ho⟩ | .project r _, hw, _, ⟨i, hi, ho⟩
  | .emit r _, hw, _, ⟨i, hi, ho⟩ | .unnest r _, hw, _, ⟨i, hi, ho⟩ =>
    ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi, ho⟩
  | .fetch r _ _, hw, _, ⟨i, hi, ho⟩ | .distinct r, hw, _, ⟨i, hi, ho⟩ =>
    ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw hi, ho⟩
  | .orderBy r _, hw, _, ⟨i, hi, hp, hs⟩ =>
    ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi, hp, SortedP.monoOn sortReads_leAt hs⟩
  | .cross a b, hw, _, ⟨x, y, hx, hy, ho⟩ =>
    ⟨x, y, Rel.AllowedI.aggShims hI hcat (r := a) hw.1 hx,
      Rel.AllowedI.aggShims hI hcat (r := b) hw.2 hy, ho⟩
  | .unionAll a b, hw, _, ⟨x, y, hx, hy, ho⟩ | .join a b .inner _, hw, _, ⟨x, y, hx, hy, ho⟩
  | .semi a b _ _, hw, _, ⟨x, y, hx, hy, ho⟩ =>
    ⟨x, y, Rel.AllowedI.aggShims hI hcat (r := a) hw.1 hx,
      Rel.AllowedI.aggShims hI hcat (r := b) hw.2.1 hy, ho⟩
  | .join a b .left _, hw, _, ⟨x, y, hx, hy, ho⟩ => by
    refine ⟨x, y, Rel.AllowedI.aggShims hI hcat (r := a) hw.1 hx,
      Rel.AllowedI.aggShims hI hcat (r := b) hw.2.1 hy, ?_⟩
    rwa [Rel.arity_aggShims] at ho
  | .window r part sort fns, hw, out, h => by
    simp only [Rel.aggShims] at h
    split at h
    · obtain ⟨i₁, ⟨i₂, ⟨i, hi, s, hs, hsort, o, hp, ho⟩, rfl⟩, rfl⟩ := h
      have hi' := Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi
      have hl : ∀ x ∈ s, x.length = r.arity cat :=
        fun x hx => Rel.AllowedI.arity hcat hw.1 hi' x (hs.mem_iff.mp hx)
      refine ⟨i, hi', s, hs, NullsSortedP.monoOn sortReads_leAt hsort, _, ?_,
        shimWindow_rows hI hl ho⟩
      rw [List.map_map]
      exact hp.map _
    · rename_i hm
      obtain ⟨i, hi, s, hs, hsort, o, hp, ho⟩ := h
      refine ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi, s, hs,
        NullsSortedP.monoOn sortReads_leAt hsort, o, hp,
        windowRowsP.monoOn (fun p hp => ?_) ho⟩
      obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp hp
      have hf' : f.emptyOpen t = false := by
        simpa using (List.any_eq_false.mp (by simpa using hm)) f hf
      exact WinFn.leAt_refAt hf' p hp
  | .aggregate r gs ms, hw, out, h => by
    simp only [Rel.aggShims] at h
    split at h
    · obtain ⟨i₁, ⟨i₂, ⟨i, hi, o, hp, ha⟩, rfl⟩, rfl⟩ := h
      refine ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi, _, ?_,
        shimAggregate_allowedP hI ha⟩
      rw [List.map_map]
      exact hp.map _
    · rename_i hm
      obtain ⟨i, hi, o, hp, ha⟩ := h
      refine ⟨i, Rel.AllowedI.aggShims hI hcat (r := r) hw.1 hi, o, hp,
        aggAllowedP.monoOn (fun p hp => ?_) ha⟩
      obtain ⟨m, hmem, hp⟩ := List.mem_flatMap.mp hp
      have hf : m.fn.emptyOpen t = false := by
        simpa using (List.any_eq_false.mp (by simpa using hm)) m hmem
      exact Measure.leAt_refAt hf p hp

/-- **The aggregate shims are sound**, for some functions `t` allows. -/
theorem Rel.AllowedP.aggShims {t : ProfileTable} {cat : Catalog} (hcat : cat.WF) {r : Rel}
    (hw : r.WF cat) {out : Relation} :
    (r.aggShims t cat).AllowedP t cat out → r.AllowedP (t.refAt aggShimOptions) cat out :=
  fun ⟨I, hI, h⟩ => ⟨I, hI.refAt, Rel.AllowedI.aggShims hI hcat hw h⟩

end Substrait
