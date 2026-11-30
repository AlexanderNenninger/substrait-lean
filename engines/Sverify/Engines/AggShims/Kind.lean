import Sverify.Core.NoDouble
import Sverify.Engines.Transfer

/-!
# Aggregate shim kinds and their shared rewrite (#2539 B2, ruling 289 R3)

An `AggShimKind` writes the reference's value at one option into an aggregate:
helper measures beside the measure, and a guard over the native column and the
helpers' columns. A kind states its own soundness, one measure at a time
(`AggShimKind.sound`, and `winSound` for a window's frame).

`Rel.aggShimsWith ks t` gives each measure the first kind of `ks` that shims it
under the table `t`, computes the helpers in the same aggregate (or window),
projects each measure through its guard, and emits the keys (or the input's
columns) with the projected measures.

`Rel.AllowedI.aggShimsWith` is proved once, for any list of kinds: a result `t`
allows for the rewritten plan is one `t.refAt (AggShimKind.options ks)` allows
for the plan. Its side condition `Rel.Covered` asks that every option of `ks`
that `t` opens at a measure's read is that measure's kind's option, so no
measure is left at another kind's opened option.
-/

namespace Substrait
open Functions
variable [Boxes.Ambient]

/-- Does `t` allow a behaviour the reference does not at the read `p`? -/
abbrev ProfileTable.opensAt (t : ProfileTable) (p : Read) : Bool := t.opens p.1 p.2.1 p.2.2

/-- **A kind of aggregate shim.** It decides `option`: for a measure whose
function it `applies` to under a table `w`, its `helpers` are computed beside
the measure, and its `guard`, of the native column `v` and the helpers' first
column `h`, is a value `t.refAt [option]` allows (`sound`), under any table `t`
the plan runs under: the shims written for one table are sound under another. Where `windows`,
it shims a window's aggregate over its frame too (`winSound`). -/
structure AggShimKind where
  /-- The option the kind decides. -/
  option : String
  /-- Does the kind shim a measure of the function under the table? -/
  applies : ProfileTable → AggFn → Bool
  /-- The measures computed beside a shimmed measure, in order. -/
  helpers : Measure → List Measure
  /-- The shimmed column, of the native column and the helpers' first. -/
  guard : Nat → Nat → Expr
  /-- The native value and the helpers' values, as `t` allows them, give
  through the guard a value `t.refAt [option]` allows. -/
  sound : ∀ {t w : ProfileTable} {I : Impl} {m : Measure} {rows : Relation} {a : Value}
    {hs : List Value} {row : Row} {v h : Nat}, I.Within t → applies w m.fn = true →
    m.AllowedP t I rows a → Forall2 (fun n x => n.AllowedP t I rows x) (helpers m) hs →
    row.getD v .null = a → (∀ i, i < hs.length → row.getD (h + i) .null = hs.getD i .null) →
    m.AllowedP (t.refAt [option]) I rows ((guard v h).eval row I)
  /-- Does the kind shim a window's aggregate too? -/
  windows : Bool
  /-- `sound` over a window's frame, the helpers over the same frame. -/
  winSound : windows = true → ∀ {t w : ProfileTable} {I : Impl} {m : Measure}
    {sort : List SortKey} {fr : Frame} {pb : List Row} {x : Row} {pa : List Row} {a : Value}
    {hs : List Value} {row : Row} {v h : Nat}, I.Within t → applies w m.fn = true →
    WinFn.AllowedP t pb x pa (.agg m sort fr) a →
    Forall2 (fun f y => WinFn.AllowedP t pb x pa f y) ((helpers m).map (WinFn.agg · sort fr)) hs →
    row.getD v .null = a → (∀ i, i < hs.length → row.getD (h + i) .null = hs.getD i .null) →
    WinFn.AllowedP (t.refAt [option]) pb x pa (.agg m sort fr) ((guard v h).eval row I)

namespace AggShimKind

/-- The options the kinds decide. -/
def options (ks : List AggShimKind) : List String := ks.map (·.option)

/-- The first kind that shims a measure of `f` under `t`. -/
def kindOf (ks : List AggShimKind) (t : ProfileTable) (f : AggFn) : Option AggShimKind :=
  ks.find? (·.applies t f)

/-- No kind decides a sort's options. -/
def SortFree (ks : List AggShimKind) : Prop :=
  "null_order" ∉ AggShimKind.options ks ∧ "clustered" ∉ AggShimKind.options ks

end AggShimKind

open AggShimKind

/-! ## The rewrite -/

/-- A measure's shim under `ks` and `t`: its kind's helpers and guard. -/
def Measure.shimWith (ks : List AggShimKind) (t : ProfileTable) (m : Measure) :
    Option (List Measure × (Nat → Nat → Expr)) :=
  (kindOf ks t m.fn).map fun k => (k.helpers m, k.guard)

/-- A window function's shim: an aggregate's, over its frame, where its kind
shims windows. -/
def WinFn.shimWith (ks : List AggShimKind) (t : ProfileTable) : WinFn →
    Option (List WinFn × (Nat → Nat → Expr))
  | .agg m sort fr => match kindOf ks t m.fn with
    | some k => if k.windows then some ((k.helpers m).map (WinFn.agg · sort fr), k.guard) else none
    | none => none
  | _ => none

section Layout
variable {α : Type}

/-- The helpers of a column's shim, none where it has no shim. -/
def shimHelpers (S : α → Option (List α × (Nat → Nat → Expr))) (x : α) : List α :=
  match S x with
  | some (hs, _) => hs
  | none => []

omit [Boxes.Ambient] in
/-- Each column's projection: its guard of its own column `v` and its helpers'
from `h`, or its own column. The next column's helpers follow this one's. -/
def guardExprs (S : α → Option (List α × (Nat → Nat → Expr))) (v h : Nat) : List α → List Expr
  | [] => []
  | x :: xs => (match S x with
      | some (_, e) => e v h
      | none => .field v) :: guardExprs S (v + 1) (h + (shimHelpers S x).length) xs

end Layout

/-- The first `g` columns, then the `n` projected ones after the `n` columns
and their `k` helpers. -/
def shimSel (g n k : Nat) : List Nat := List.range g ++ (List.range n).map (g + n + k + ·)

/-- The aggregate with each shimmed measure's helpers after the measures, and
each measure read through its guard. -/
def shimAggregate (ks : List AggShimKind) (t : ProfileTable) (r : Rel) (gs : List Expr)
    (ms : List Measure) : Rel :=
  let hs := ms.flatMap (shimHelpers (Measure.shimWith ks t))
  .emit (.project (.aggregate r gs (ms ++ hs))
      (guardExprs (Measure.shimWith ks t) gs.length (gs.length + ms.length) ms))
    (shimSel gs.length ms.length hs.length)

/-- The window with each shimmed function's helpers after the functions, each
function read through its guard, and the input's `a` columns kept. -/
def shimWindow (ks : List AggShimKind) (t : ProfileTable) (a : Nat) (r : Rel) (part : List Nat)
    (sort : List SortKey) (fns : List WinFn) : Rel :=
  let hs := fns.flatMap (shimHelpers (WinFn.shimWith ks t))
  .emit (.project (.window r part sort (fns ++ hs))
      (guardExprs (WinFn.shimWith ks t) a (a + fns.length) fns))
    (shimSel a fns.length hs.length)

/-- **The plan with the shims of `ks` written** for the table `t`. The catalog
gives a window's input arity. -/
def Rel.aggShimsWith (ks : List AggShimKind) (t : ProfileTable) (cat : Catalog) : Rel → Rel
  | .read tb => .read tb
  | .values n rows => .values n rows
  | .filter r c => .filter (r.aggShimsWith ks t cat) c
  | .project r es => .project (r.aggShimsWith ks t cat) es
  | .emit r m => .emit (r.aggShimsWith ks t cat) m
  | .cross a b => .cross (a.aggShimsWith ks t cat) (b.aggShimsWith ks t cat)
  | .join a b ty on => .join (a.aggShimsWith ks t cat) (b.aggShimsWith ks t cat) ty on
  | .fetch r o c => .fetch (r.aggShimsWith ks t cat) o c
  | .unionAll a b => .unionAll (a.aggShimsWith ks t cat) (b.aggShimsWith ks t cat)
  | .window r part sort fns =>
    if fns.any (WinFn.shimWith ks t · |>.isSome) then
      shimWindow ks t (r.arity cat) (r.aggShimsWith ks t cat) part sort fns
    else .window (r.aggShimsWith ks t cat) part sort fns
  | .semi a b anti on => .semi (a.aggShimsWith ks t cat) (b.aggShimsWith ks t cat) anti on
  | .orderBy r keys => .orderBy (r.aggShimsWith ks t cat) keys
  | .distinct r => .distinct (r.aggShimsWith ks t cat)
  | .aggregate r gs ms =>
    if ms.any (Measure.shimWith ks t · |>.isSome) then shimAggregate ks t (r.aggShimsWith ks t cat) gs ms
    else .aggregate (r.aggShimsWith ks t cat) gs ms
  | .unnest r c => .unnest (r.aggShimsWith ks t cat) c

/-! ## Coverage -/

/-- Each read of `m` at an option of `ks` that `t` opens is the option of
`m`'s kind, with the shims written for `w`. -/
def Measure.CoveredBy (ks : List AggShimKind) (w t : ProfileTable) (m : Measure) : Prop :=
  ∀ p ∈ m.reads, p.2.1 ∈ AggShimKind.options ks → t.opensAt p = true →
    ∃ k, kindOf ks w m.fn = some k ∧ p.2.1 = k.option

/-- `Measure.CoveredBy` with the shims written for the table the plan runs under. -/
abbrev Measure.Covered (ks : List AggShimKind) (t : ProfileTable) (m : Measure) : Prop :=
  m.CoveredBy ks t t

/-- The same for a window function, whose kind must shim windows. -/
def WinFn.CoveredBy (ks : List AggShimKind) (w t : ProfileTable) (f : WinFn) : Prop :=
  ∀ p ∈ f.reads, p.2.1 ∈ AggShimKind.options ks → t.opensAt p = true → match f with
    | .agg m _ _ => ∃ k, kindOf ks w m.fn = some k ∧ k.windows = true ∧ p.2.1 = k.option
    | _ => False

abbrev WinFn.Covered (ks : List AggShimKind) (t : ProfileTable) (f : WinFn) : Prop :=
  f.CoveredBy ks t t

/-- Every measure and window function of the plan is covered. -/
def Rel.CoveredBy (ks : List AggShimKind) (w t : ProfileTable) : Rel → Prop
  | .read _ | .values _ _ => True
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .orderBy r _ | .distinct r
  | .unnest r _ => r.CoveredBy ks w t
  | .cross a b | .join a b _ _ | .unionAll a b | .semi a b _ _ => a.CoveredBy ks w t ∧ b.CoveredBy ks w t
  | .window r _ _ fns => r.CoveredBy ks w t ∧ ∀ f ∈ fns, f.CoveredBy ks w t
  | .aggregate r _ ms => r.CoveredBy ks w t ∧ ∀ m ∈ ms, m.CoveredBy ks w t

abbrev Rel.Covered (ks : List AggShimKind) (t : ProfileTable) (r : Rel) : Prop :=
  r.CoveredBy ks t t

/-- A plan is covered where every measure and window function is. -/
theorem Rel.covered_of {ks : List AggShimKind} {t : ProfileTable} (hm : ∀ m : Measure, m.Covered ks t)
    (hf : ∀ f : WinFn, f.Covered ks t) : ∀ r : Rel, r.Covered ks t
  | .read _ | .values _ _ => trivial
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .orderBy r _ | .distinct r
  | .unnest r _ => Rel.covered_of hm hf r
  | .cross a b | .join a b _ _ | .unionAll a b | .semi a b _ _ =>
    ⟨Rel.covered_of hm hf a, Rel.covered_of hm hf b⟩
  | .window r _ _ _ => ⟨Rel.covered_of hm hf r, fun f _ => hf f⟩
  | .aggregate r _ _ => ⟨Rel.covered_of hm hf r, fun m _ => hm m⟩

/-! ## Tables -/

section Tables
variable {t : ProfileTable}

omit [Boxes.Ambient] in
/-- `t` is within `t.refAt os` at a read off `os`, or at one `t` does not open. -/
theorem ProfileTable.leAt_self_refAt {os : List String} {p : Read}
    (h : p.2.1 ∈ os → t.opensAt p = false) : t.LeAt (t.refAt os) p := by
  intro b hb
  refine ⟨b, ?_, by simp [behaviourLe]⟩
  by_cases ho : p.2.1 ∈ os
  · rw [ProfileTable.refAt_allows_of_mem ho]
    have hc := h ho
    simp only [ProfileTable.opensAt, ProfileTable.opens, List.any_eq_false] at hc
    simpa using hc b hb
  · rwa [ProfileTable.refAt_allows_of_not_mem ho]

omit [Boxes.Ambient] in
/-- `t.refAt os` is within `t.refAt os'` for `os ⊆ os'`, at a read off
`os' \ os` or at one `t` does not open. -/
theorem ProfileTable.leAt_refAt_refAt {os os' : List String} {p : Read} (hs : ∀ o ∈ os, o ∈ os')
    (h : p.2.1 ∈ os' → p.2.1 ∉ os → t.opensAt p = false) : (t.refAt os).LeAt (t.refAt os') p := by
  intro b hb
  by_cases ho : p.2.1 ∈ os
  · rw [ProfileTable.refAt_allows_of_mem ho] at hb
    exact ⟨b, by rwa [ProfileTable.refAt_allows_of_mem (hs _ ho)], by simp [behaviourLe]⟩
  · rw [ProfileTable.refAt_allows_of_not_mem ho] at hb
    exact ProfileTable.leAt_self_refAt (h · ho) b hb

end Tables

section Kinds
variable {ks : List AggShimKind} {t w : ProfileTable} {k : AggShimKind}

theorem AggShimKind.mem_of_kindOf {f : AggFn} (h : kindOf ks t f = some k) : k ∈ ks :=
  List.mem_of_find?_eq_some h

theorem AggShimKind.applies_of_kindOf {f : AggFn} (h : kindOf ks t f = some k) :
    k.applies t f = true := by
  simpa using List.find?_some h

/-- A covered measure's reads, from its kind's option to all of `ks`'s. -/
theorem Measure.leAt_kind {m : Measure} (hc : m.CoveredBy ks w t) (hk : kindOf ks w m.fn = some k) :
    ∀ p ∈ m.reads, (t.refAt [k.option]).LeAt (t.refAt (AggShimKind.options ks)) p := by
  intro p hp
  refine ProfileTable.leAt_refAt_refAt (fun o ho => ?_) fun ho hn => ?_
  · simp only [List.mem_singleton] at ho
    exact ho ▸ List.mem_map.mpr ⟨k, mem_of_kindOf hk, rfl⟩
  · cases hop : t.opensAt p
    · rfl
    · obtain ⟨k', hk', he⟩ := hc p hp ho hop
      rw [hk] at hk'
      cases hk'
      exact absurd (by simp [he]) hn

/-- A covered measure with no kind reads no option of `ks` that `t` opens. -/
theorem Measure.leAt_none {m : Measure} (hc : m.CoveredBy ks w t) (hk : kindOf ks w m.fn = none) :
    ∀ p ∈ m.reads, t.LeAt (t.refAt (AggShimKind.options ks)) p := by
  intro p hp
  refine ProfileTable.leAt_self_refAt fun ho => ?_
  cases hop : t.opensAt p
  · rfl
  · obtain ⟨k', hk', -⟩ := hc p hp ho hop
    rw [hk] at hk'
    cases hk'

theorem WinFn.leAt_kind {m : Measure} {sort : List SortKey} {fr : Frame}
    (hc : (WinFn.agg m sort fr).CoveredBy ks w t) (hk : kindOf ks w m.fn = some k) :
    ∀ p ∈ (WinFn.agg m sort fr).reads, (t.refAt [k.option]).LeAt (t.refAt (AggShimKind.options ks)) p := by
  intro p hp
  refine ProfileTable.leAt_refAt_refAt (fun o ho => ?_) fun ho hn => ?_
  · simp only [List.mem_singleton] at ho
    exact ho ▸ List.mem_map.mpr ⟨k, mem_of_kindOf hk, rfl⟩
  · cases hop : t.opensAt p
    · rfl
    · obtain ⟨k', hk', -, he⟩ := hc p hp ho hop
      rw [hk] at hk'
      cases hk'
      exact absurd (by simp [he]) hn

/-- A covered window function with no shim reads no option of `ks` that `t`
opens. -/
theorem WinFn.leAt_none {f : WinFn} (hc : f.CoveredBy ks w t) (hk : WinFn.shimWith ks w f = none) :
    ∀ p ∈ f.reads, t.LeAt (t.refAt (AggShimKind.options ks)) p := by
  intro p hp
  refine ProfileTable.leAt_self_refAt fun ho => ?_
  cases hop : t.opensAt p
  · rfl
  · have := hc p hp ho hop
    cases f with
    | agg m sort fr =>
      obtain ⟨k', hk', hw, -⟩ := this
      simp [WinFn.shimWith, hk', hw] at hk
    | _ => exact this.elim

omit [Boxes.Ambient] in
theorem sortReads_opt {keys : List SortKey} {p : Read} (hp : p ∈ sortReads keys) :
    p.2.1 = "null_order" ∨ p.2.1 = "clustered" := by
  simp only [sortReads, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨k, -, rfl⟩ | hp
  · exact .inl rfl
  · split at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact .inr rfl
    · simp at hp

theorem sortReads_leAt (hks : SortFree ks) {keys : List SortKey} :
    ∀ p ∈ sortReads keys, t.LeAt (t.refAt (AggShimKind.options ks)) p :=
  fun _ hp => ProfileTable.leAt_self_refAt fun ho => by
    rcases sortReads_opt hp with h | h <;> rw [h] at ho
    · exact absurd ho hks.1
    · exact absurd ho hks.2

end Kinds

/-! ## The guards, one lemma for aggregates and windows -/

section Guards
variable {α β : Type}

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
theorem getD_append_left {l l' : List β} {d : β} {i : Nat} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [Boxes.Ambient] in
theorem getD_append_right {l l' : List β} {d : β} {i : Nat} :
    (l ++ l').getD (l.length + i) d = l'.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- **The projected columns**: each column with a shim through its guard, each
other one as it is, relate by `Q`, from the columns' values `as` (from `v`)
and the helpers' `bs` (from `h`) of the row. `P` relates a column to its
value and `R` a helper to its. -/
theorem guardExprs_forall2 {S : α → Option (List α × (Nat → Nat → Expr))}
    {P R Q : α → Value → Prop} {I : Impl} {row : Row}
    (hs : ∀ x hs e, S x = some (hs, e) → ∀ a bs v h, P x a → Forall2 R hs bs →
      row.getD v .null = a → (∀ i, i < bs.length → row.getD (h + i) .null = bs.getD i .null) →
      Q x ((e v h).eval row I))
    (hn : ∀ x, S x = none → ∀ a, P x a → Q x a) :
    ∀ {xs : List α} {as bs : List Value} {v h : Nat}, Forall2 P xs as →
      Forall2 R (xs.flatMap (shimHelpers S)) bs →
      (∀ j, j < as.length → row.getD (v + j) .null = as.getD j .null) →
      (∀ i, i < bs.length → row.getD (h + i) .null = bs.getD i .null) →
      Forall2 Q xs ((guardExprs S v h xs).map (·.eval row I))
  | _, _, _, _, _, .nil, _, _, _ => .nil
  | x :: xs, a :: as, bs, v, h, .cons hxa ht, hb, hva, hvb => by
    rw [List.flatMap_cons] at hb
    obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := Forall2.append_inv hb
    have hl := hb₁.length_eq
    refine .cons ?_ (guardExprs_forall2 hs hn ht hb₂ (fun j hj => ?_) (fun i hi => ?_))
    · have h0 : row.getD v .null = a := by simpa using hva 0 (by simp)
      have h1 : ∀ i, i < b₁.length → row.getD (h + i) .null = b₁.getD i .null := fun i hi => by
        rw [hvb i (by simp; omega), getD_append_left hi]
      unfold shimHelpers at hb₁
      cases hS : S x with
      | none =>
        simp only [Expr.eval, h0]
        exact hn x hS a hxa
      | some p =>
        obtain ⟨hs', e⟩ := p
        simp only [hS] at hb₁ ⊢
        exact hs x hs' e hS a b₁ v h hxa hb₁ h0 h1
    · have := hva (j + 1) (by simp; omega)
      rwa [show v + (j + 1) = v + 1 + j by omega] at this
    · have := hvb (b₁.length + i) (by simp; omega)
      rw [getD_append_right, ← Nat.add_assoc, ← hl] at this
      exact this

end Guards

/-! ## The rows -/

omit [Boxes.Ambient] in
theorem getD_mid {k a b : List Value} {j : Nat} (hj : j < a.length) :
    (k ++ (a ++ b)).getD (k.length + j) .null = a.getD j .null := by
  rw [getD_append_right, getD_append_left hj]

omit [Boxes.Ambient] in
theorem getD_right {k a b : List Value} {j : Nat} :
    (k ++ (a ++ b)).getD (k.length + a.length + j) .null = b.getD j .null := by
  rw [Nat.add_assoc, getD_append_right, getD_append_right]

omit [Boxes.Ambient] in
/-- **The emitted row** is the first columns and the projected ones. -/
theorem shimSel_row {k rest evs : List Value} {n m : Nat} (hr : rest.length = n + m)
    (he : evs.length = n) :
    (shimSel k.length n m).map (fun i => (k ++ rest ++ evs).getD i .null) = k ++ evs := by
  apply List.ext_getElem
  · simp [shimSel, he]
  · intro i h₁ h₂
    simp only [shimSel, List.getElem_map, List.getElem_append, List.length_range, List.getElem_range]
    split
    · rename_i hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
    · rename_i hi
      have hl : (k ++ rest).length ≤ k.length + n + m + (i - k.length) := by simp [hr]; omega
      have hj : k.length + n + m + (i - k.length) - (k ++ rest).length = i - k.length := by
        simp only [List.length_append, hr]; omega
      have hb : i - k.length < evs.length := by simp [shimSel] at h₁; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl, hj, List.getElem?_eq_getElem hb,
        Option.getD_some]

omit [Boxes.Ambient] in
theorem guardExprs_length {α : Type} (S : α → Option (List α × (Nat → Nat → Expr))) :
    ∀ (v h : Nat) (xs : List α), (guardExprs S v h xs).length = xs.length
  | _, _, [] => rfl
  | _, _, _ :: xs => by simp [guardExprs, guardExprs_length S _ _ xs]

/-- **A shimmed row**, read back through its projection: the first columns `k`
and columns `Q` relates, from the columns' values and their helpers'. -/
theorem shim_row {α : Type} {S : α → Option (List α × (Nat → Nat → Expr))}
    {P R Q : α → Value → Prop} {I : Impl} {xs : List α} {k vs : List Value}
    (hs : ∀ x hs e, S x = some (hs, e) → ∀ a bs v h (row : Row), P x a → Forall2 R hs bs →
      row.getD v .null = a → (∀ i, i < bs.length → row.getD (h + i) .null = bs.getD i .null) →
      Q x ((e v h).eval row I))
    (hn : ∀ x, S x = none → ∀ a, P x a → Q x a)
    (ha : ∀ {as}, Forall2 R xs as → Forall2 P xs as)
    (hv : Forall2 R (xs ++ xs.flatMap (shimHelpers S)) vs) :
    ∃ evs, (shimSel k.length xs.length (xs.flatMap (shimHelpers S)).length).map
        ((k ++ vs ++ (guardExprs S k.length (k.length + xs.length) xs).map
          (·.eval (k ++ vs) I)).getD · .null) = k ++ evs ∧ Forall2 Q xs evs := by
  obtain ⟨a, b, rfl, hra, hb⟩ := Forall2.append_inv hv
  have hla := hra.length_eq
  have hlb := hb.length_eq
  refine ⟨_, shimSel_row (by simp only [List.length_append]; omega) (by simp [guardExprs_length]),
    guardExprs_forall2 (fun x hs' e he a' bs v h => hs x hs' e he a' bs v h _) hn (ha hra) hb
      (fun j hj => getD_mid hj) (fun i _ => ?_)⟩
  rw [hla]
  exact getD_right

/-! ## The plan -/

theorem Rel.arity_aggShimsWith (ks : List AggShimKind) (t : ProfileTable) (cat : Catalog) :
    ∀ r : Rel, (r.aggShimsWith ks t cat).arity cat = r.arity cat
  | .read _ | .values _ _ => rfl
  | .filter r _ | .fetch r _ _ | .orderBy r _ | .distinct r | .unnest r _ =>
    Rel.arity_aggShimsWith ks t cat r
  | .project r _ => by
    simp only [Rel.aggShimsWith, Rel.arity, Rel.arity_aggShimsWith ks t cat r]
  | .window r _ _ _ => by
    simp only [Rel.aggShimsWith]
    split <;> simp [shimWindow, Rel.arity, shimSel, Rel.arity_aggShimsWith ks t cat r]
  | .emit _ _ => rfl
  | .cross a b | .join a b _ _ => by
    simp only [Rel.aggShimsWith, Rel.arity, Rel.arity_aggShimsWith ks t cat a,
      Rel.arity_aggShimsWith ks t cat b]
  | .unionAll a _ | .semi a _ _ _ => Rel.arity_aggShimsWith ks t cat a
  | .aggregate _ gs ms => by
    simp only [Rel.aggShimsWith]
    split <;> simp [shimAggregate, Rel.arity, shimSel]

section Plan
variable {ks : List AggShimKind} {t w : ProfileTable} {I : Impl}

/-- One measure: shimmed by its kind (`AggShimKind.sound`), or as it is. -/
theorem Measure.shimWith_sound (hI : I.Within t) {rows : Relation} :
    ∀ (m : Measure) hs e, Measure.shimWith ks w m = some (hs, e) → ∀ a bs v h (row : Row),
      m.CoveredBy ks w t ∧ m.AllowedP t I rows a → Forall2 (fun n x => n.AllowedP t I rows x) hs bs →
      row.getD v .null = a → (∀ i, i < bs.length → row.getD (h + i) .null = bs.getD i .null) →
      m.AllowedP (t.refAt (AggShimKind.options ks)) I rows ((e v h).eval row I) := by
  intro m hs e he a bs v h row ⟨hc, ha⟩ hb hv hh
  cases hk : kindOf ks w m.fn with
  | none => simp [Measure.shimWith, hk] at he
  | some k =>
    simp only [Measure.shimWith, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Measure.AllowedP.monoOn (Measure.leAt_kind hc hk)
      (k.sound hI (applies_of_kindOf hk) ha hb hv hh)

theorem Measure.shimWith_none {rows : Relation} :
    ∀ (m : Measure), Measure.shimWith ks w m = none → ∀ a, m.CoveredBy ks w t ∧ m.AllowedP t I rows a →
      m.AllowedP (t.refAt (AggShimKind.options ks)) I rows a := by
  intro m he a ⟨hc, ha⟩
  have hk : kindOf ks w m.fn = none := by simpa [Measure.shimWith] using he
  exact Measure.AllowedP.monoOn (Measure.leAt_none hc hk) ha

theorem WinFn.shimWith_sound (hI : I.Within t) {pb : List Row} {x : Row} {pa : List Row} :
    ∀ (f : WinFn) hs e, WinFn.shimWith ks w f = some (hs, e) → ∀ a bs v h (row : Row),
      f.CoveredBy ks w t ∧ f.AllowedP t pb x pa a → Forall2 (fun g y => g.AllowedP t pb x pa y) hs bs →
      row.getD v .null = a → (∀ i, i < bs.length → row.getD (h + i) .null = bs.getD i .null) →
      f.AllowedP (t.refAt (AggShimKind.options ks)) pb x pa ((e v h).eval row I) := by
  intro f hs e he a bs v h row ⟨hc, ha⟩ hb hv hh
  cases f with
  | agg m sort fr =>
    cases hk : kindOf ks w m.fn with
    | none => simp [WinFn.shimWith, hk] at he
    | some k =>
      cases hw : k.windows
      · simp [WinFn.shimWith, hk, hw] at he
      · simp only [WinFn.shimWith, hk, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact WinFn.AllowedP.monoOn (WinFn.leAt_kind hc hk)
          (k.winSound hw hI (applies_of_kindOf hk) ha hb hv hh)
  | _ => simp [WinFn.shimWith] at he

/-- **One shimmed aggregate**: a result `t` allows for it, read back through its
projection, is one `t.refAt` allows for the aggregate, its measures covered. -/
theorem shimAggregate_allowedP (hI : I.Within t) {gs : List Expr} {ms : List Measure}
    {i o : Relation} (hc : ∀ m ∈ ms, m.CoveredBy ks w t)
    (h : aggAllowedP t I gs (ms ++ ms.flatMap (shimHelpers (Measure.shimWith ks w))) i o) :
    aggAllowedP (t.refAt (AggShimKind.options ks)) I gs ms i
      (o.map fun row => (shimSel gs.length ms.length
          (ms.flatMap (shimHelpers (Measure.shimWith ks w))).length).map
        ((row ++ (guardExprs (Measure.shimWith ks w) gs.length (gs.length + ms.length) ms).map
          (·.eval row I)).getD · .null)) := by
  have hrow : ∀ {rows : Relation} {k vs : List Value}, k.length = gs.length →
      Forall2 (fun m v => m.AllowedP t I rows v)
        (ms ++ ms.flatMap (shimHelpers (Measure.shimWith ks w))) vs →
      ∃ evs, (shimSel gs.length ms.length (ms.flatMap (shimHelpers (Measure.shimWith ks w))).length).map
        ((k ++ vs ++ (guardExprs (Measure.shimWith ks w) gs.length (gs.length + ms.length) ms).map
          (·.eval (k ++ vs) I)).getD · .null) = k ++ evs ∧
        Forall2 (fun m v => m.AllowedP (t.refAt (AggShimKind.options ks)) I rows v) ms evs := by
    intro rows k vs hk hv
    rw [← hk]
    exact shim_row (P := fun m v => m.CoveredBy ks w t ∧ m.AllowedP t I rows v)
      (R := fun m v => m.AllowedP t I rows v)
      (Measure.shimWith_sound hI) Measure.shimWith_none
      (fun ha => Forall2.imp_mem (R := fun m v => m.AllowedP t I rows v)
        (fun m hm _ hv => ⟨hc m hm, hv⟩) ha) hv
  by_cases hg : gs.isEmpty = true
  · simp only [aggAllowedP, hg, ↓reduceIte] at h ⊢
    obtain ⟨vs, rfl, hv⟩ := h
    have hg' : gs = [] := List.isEmpty_iff.mp hg
    subst hg'
    obtain ⟨evs, he, hevs⟩ := hrow (k := []) rfl hv
    exact ⟨evs, by simpa using he, hevs⟩
  · simp only [aggAllowedP, hg, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨ks', hks, h⟩ := h
    refine ⟨ks', hks, Forall2.map_right_mem (fun k hk row ⟨vs, hrow', hv⟩ => ?_) h⟩
    subst hrow'
    have hl : k.length = gs.length := by
      obtain ⟨y, hy, -, he⟩ := hks.2.1 k hk
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      rcases he with rfl | rfl <;> simp [groupKey, Row.canon]
    exact hrow hl hv

/-- **A shimmed window's rows**, read back through its projection, are ones
`t.refAt` allows for the window, on an input whose rows have `n` columns. -/
theorem shimWindow_rows (hI : I.Within t) {part : List Nat} {fns : List WinFn} {n : Nat}
    (hc : ∀ f ∈ fns, f.CoveredBy ks w t) :
    ∀ {before s : List Row} {out : Relation}, (∀ x ∈ s, x.length = n) →
      windowRowsP t part (fns ++ fns.flatMap (shimHelpers (WinFn.shimWith ks w))) before s out →
      windowRowsP (t.refAt (AggShimKind.options ks)) part fns before s
        (out.map fun row => (shimSel n fns.length
            (fns.flatMap (shimHelpers (WinFn.shimWith ks w))).length).map
          ((row ++ (guardExprs (WinFn.shimWith ks w) n (n + fns.length) fns).map
            (·.eval row I)).getD · .null))
  | _, [], _, _, h => by simp only [windowRowsP, windowRowsWith] at h ⊢; simp [h]
  | before, x :: after, _, hl, ⟨vs, rest, rfl, hv, hr⟩ => by
    have hx : x.length = n := hl x (List.mem_cons_self ..)
    subst hx
    obtain ⟨evs, he, hevs⟩ := shim_row (k := x)
      (P := fun f v => f.CoveredBy ks w t ∧
        f.AllowedP t (before.filter (samePart part x)) x (after.filter (samePart part x)) v)
      (R := fun f v =>
        f.AllowedP t (before.filter (samePart part x)) x (after.filter (samePart part x)) v)
      (WinFn.shimWith_sound hI) (fun f hf a ⟨hc', ha⟩ => WinFn.AllowedP.monoOn (WinFn.leAt_none hc' hf) ha)
      (fun ha => Forall2.imp_mem (R := fun f v =>
          f.AllowedP t (before.filter (samePart part x)) x (after.filter (samePart part x)) v)
        (fun f hf _ hv => ⟨hc f hf, hv⟩) ha) hv
    exact ⟨evs, _, by simp only [List.map_cons, he], hevs,
      shimWindow_rows hI hc (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr⟩

/-- **The shims of `ks` are sound**: a result `t` allows for the plan rewritten
with the shims written for any table `w`, with functions `t` allows, is one `t.refAt (AggShimKind.options ks)` allows for the
plan, for a covered, well-formed plan on a well-formed catalog. -/
theorem Rel.AllowedI.aggShimsWithBy (hks : SortFree ks) (hI : I.Within t) {cat : Catalog}
    (hcat : cat.WF) :
    ∀ {r : Rel}, r.WF cat → r.CoveredBy ks w t → ∀ {out : Relation},
      (r.aggShimsWith ks w cat).AllowedI t I cat out → r.AllowedI (t.refAt (AggShimKind.options ks)) I cat out
  | .read _, _, _, _, ho | .values _ _, _, _, _, ho => ho
  | .filter r _, hw, hc, _, ⟨i, hi, ho⟩ | .project r _, hw, hc, _, ⟨i, hi, ho⟩
  | .emit r _, hw, hc, _, ⟨i, hi, ho⟩ | .unnest r _, hw, hc, _, ⟨i, hi, ho⟩ =>
    ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc hi, ho⟩
  | .fetch r _ _, hw, hc, _, ⟨i, hi, ho⟩ | .distinct r, hw, hc, _, ⟨i, hi, ho⟩ =>
    ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw hc hi, ho⟩
  | .orderBy r _, hw, hc, _, ⟨i, hi, hp, hs⟩ =>
    ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc hi, hp,
      SortedP.monoOn (sortReads_leAt hks) hs⟩
  | .cross a b, hw, hc, _, ⟨x, y, hx, hy, ho⟩ =>
    ⟨x, y, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := a) hw.1 hc.1 hx,
      Rel.AllowedI.aggShimsWithBy hks hI hcat (r := b) hw.2 hc.2 hy, ho⟩
  | .unionAll a b, hw, hc, _, ⟨x, y, hx, hy, ho⟩
  | .join a b .inner _, hw, hc, _, ⟨x, y, hx, hy, ho⟩
  | .semi a b _ _, hw, hc, _, ⟨x, y, hx, hy, ho⟩ =>
    ⟨x, y, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := a) hw.1 hc.1 hx,
      Rel.AllowedI.aggShimsWithBy hks hI hcat (r := b) hw.2.1 hc.2 hy, ho⟩
  | .join a b .left _, hw, hc, _, ⟨x, y, hx, hy, ho⟩ => by
    refine ⟨x, y, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := a) hw.1 hc.1 hx,
      Rel.AllowedI.aggShimsWithBy hks hI hcat (r := b) hw.2.1 hc.2 hy, ?_⟩
    rwa [Rel.arity_aggShimsWith] at ho
  | .window r part sort fns, hw, hc, out, h => by
    simp only [Rel.aggShimsWith] at h
    split at h
    · obtain ⟨i₁, ⟨i₂, ⟨i, hi, s, hs, hsort, o, hp, ho⟩, rfl⟩, rfl⟩ := h
      have hi' := Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc.1 hi
      have hl : ∀ x ∈ s, x.length = r.arity cat :=
        fun x hx => Rel.AllowedI.arity hcat hw.1 hi' x (hs.mem_iff.mp hx)
      refine ⟨i, hi', s, hs, NullsSortedP.monoOn (sortReads_leAt hks) hsort, _, ?_,
        shimWindow_rows hI hc.2 hl ho⟩
      rw [List.map_map]
      exact hp.map _
    · rename_i hm
      obtain ⟨i, hi, s, hs, hsort, o, hp, ho⟩ := h
      refine ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc.1 hi, s, hs,
        NullsSortedP.monoOn (sortReads_leAt hks) hsort, o, hp,
        windowRowsP.monoOn (fun p hp => ?_) ho⟩
      obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp hp
      have hf' : WinFn.shimWith ks w f = none := by
        simp only [List.any_eq_true, not_exists, not_and, Option.isSome_iff_ne_none,
          Decidable.not_not] at hm
        exact hm f hf
      exact WinFn.leAt_none (hc.2 f hf) hf' p hp
  | .aggregate r gs ms, hw, hc, out, h => by
    simp only [Rel.aggShimsWith] at h
    split at h
    · obtain ⟨i₁, ⟨i₂, ⟨i, hi, o, hp, ha⟩, rfl⟩, rfl⟩ := h
      refine ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc.1 hi, _, ?_,
        shimAggregate_allowedP hI hc.2 ha⟩
      rw [List.map_map]
      exact hp.map _
    · rename_i hm
      obtain ⟨i, hi, o, hp, ha⟩ := h
      refine ⟨i, Rel.AllowedI.aggShimsWithBy hks hI hcat (r := r) hw.1 hc.1 hi, o, hp,
        aggAllowedP.monoOn (fun p hp => ?_) ha⟩
      obtain ⟨m, hmem, hp⟩ := List.mem_flatMap.mp hp
      have hf : kindOf ks w m.fn = none := by
        simp only [List.any_eq_true, not_exists, not_and, Option.isSome_iff_ne_none,
          Decidable.not_not] at hm
        simpa [Measure.shimWith] using hm m hmem
      exact Measure.leAt_none (hc.2 m hmem) hf p hp

/-- **The shims of `ks` are sound**: a result `t` allows for the rewritten
plan, with functions `t` allows, is one `t.refAt (AggShimKind.options ks)` allows for the
plan, for a covered, well-formed plan on a well-formed catalog. -/
theorem Rel.AllowedI.aggShimsWith (hks : SortFree ks) (hI : I.Within t) {cat : Catalog}
    (hcat : cat.WF) {r : Rel} (hw : r.WF cat) (hc : r.Covered ks t) {out : Relation}
    (h : (r.aggShimsWith ks t cat).AllowedI t I cat out) :
    r.AllowedI (t.refAt (AggShimKind.options ks)) I cat out :=
  Rel.AllowedI.aggShimsWithBy hks hI hcat hw hc h

end Plan

end Substrait
