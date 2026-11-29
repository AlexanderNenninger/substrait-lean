import Sverify.Analysis.Contracts.Sound
import Sverify.Core.AllowedP

/-!
# The analysis over an engine's approximate choices (#2539 C1)

`Rel.AllowedI t Impl.lean` is what a table `t` allows a plan: the reference's
results, with the engine's choices at the options `AggFn.AllowedP` interprets
(`sum_order`, `stat_algo`, `quantile_interp`) and at `window_sum_algo`. Where `t`
is the reference's elsewhere (`ProfileTable.Approx`), the analysis with
`approx := true` describes every row of every such result, as it describes every
row of every order the reference allows (`Rel.aeval_sound_allSz`). The proofs
mirror the reference's case by case; `OrderAllowed` and its theorems stay as they
are.

The window keys `T` are taken sound over the same results (`WindowKeys.SoundAllI`):
`WindowKeys.none` is, and a later step proves the analysis's own keys.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- What the analysis needs of a table to describe what it allows with
`approx := true`: the reference's NULL placement at every sort key, no
behaviour beyond the reference's at an aggregate option `AggFn.AllowedP` does not
interpret (`AggExtra`), and only the modelled interpolations of `QUANTILE_CONT`. -/
structure ProfileTable.Approx (t : ProfileTable) : Prop where
  nulls : ∀ k nf, NullOk t k nf ↔ NullOk Profile.reference.table k nf
  noAggExtra : ∀ f vs, ¬AggExtra t f vs
  quant : ∀ b ∈ t.allows "agg.quant" "quantile_interp" [],
    b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF"

/-- Under the reference's NULL placement, a sort `t` allows is `sortLe`'s. -/
theorem ProfileTable.Approx.sorted {t : ProfileTable} (ht : t.Approx) {keys : List SortKey}
    {out : Relation} (h : NullsSortedP t keys out) : out.Pairwise (sortLe keys · · = true) :=
  let ⟨nfs, hn, hs⟩ := h
  (NullsSortedP.reference keys out).mp ⟨nfs, Forall2.imp (fun k nf h => (ht.nulls k nf).mp h) hn, hs⟩

/-- The window keys are keys of every result `t` allows their input. -/
def WindowKeys.SoundAllI (T : WindowKeys) (t : ProfileTable) (cat : Catalog) : Prop :=
  ∀ r part sort, T r part sort = true → r.WF cat → ∀ {i : Relation}, r.AllowedI t Impl.lean cat i →
    KeyOn (part ++ sort.map (·.col)) i

theorem WindowKeys.none_soundAllI (t : ProfileTable) (cat : Catalog) :
    WindowKeys.none.SoundAllI t cat :=
  fun _ _ _ h => by simp [WindowKeys.none] at h

/-! ## Windows -/

omit [Boxes.Ambient] in
theorem windowRowsWith_length {A : List Row → Row → List Row → WinFn → Value → Prop}
    {part : List Nat} {fns : List WinFn} :
    ∀ {before s : List Row} {o : Relation}, windowRowsWith A part fns before s o → o.length = s.length
  | _, [], _, h => by simp only [windowRowsWith] at h; subst h; rfl
  | _, _ :: _, _, ⟨_, _, rfl, _, hr⟩ => by simp [windowRowsWith_length hr]

/-- A row of a window's output under `t`, as `mem_windowRowsA_sorted` gives one of the
reference's: the input split around the row, with each function's value one
`WinFn.AllowedP` allows. -/
theorem mem_windowRowsP_sorted {t : ProfileTable} {part : List Nat} {sort : List SortKey}
    {fns : List WinFn} {s o : Relation} {row : Row} (hs : s.Pairwise (sortLe sort · · = true))
    (ho : windowRowsP t part fns [] s o) (h : row ∈ o) :
    ∃ b x a vs, s = b ++ x :: a ∧ row = x ++ vs ∧
      Forall2 (fun f v => f.AllowedP t (b.filter (samePart part x)) x (a.filter (samePart part x)) v)
        fns vs ∧
      (∀ y ∈ b, sortLe sort y x = true) ∧ (∀ y ∈ a, sortLe sort x y = true) ∧
      ∀ y, (y = x ∨ y ∈ b ∨ y ∈ a) → y ∈ s := by
  obtain ⟨b, x, a, vs, he, rfl, hv⟩ := mem_windowRowsWith ho h
  rw [List.nil_append] at he
  have hs' := hs
  rw [he, List.pairwise_append, List.pairwise_cons] at hs'
  refine ⟨b, x, a, vs, he, rfl, hv, fun y hy => hs'.2.2 y hy x (by simp), fun y hy => hs'.2.1.1 y hy,
    fun y hy => ?_⟩
  rw [he]; rcases hy with rfl | hy | hy <;> simp [*]

/-! ## Row bounds -/

/-- **Row bounds hold on every result a table allows**, whatever its functions. -/
theorem Rel.maxRows_sound_allI {t : ProfileTable} {I : Impl} {cat : Catalog} :
    ∀ {r : Rel} {n : Nat}, r.maxRows = some n → ∀ {out : Relation}, r.AllowedI t I cat out →
      out.length ≤ n
  | .read _, _, h, _, _ => by simp [maxRows] at h
  | .values _ _, _, h, _, ho => by
    simp only [maxRows, Option.some.injEq] at h; rw [ho.length_eq, h]; exact Nat.le_refl _
  | .filter r _, _, h, _, ⟨i, hi, rfl⟩ => by
    simp only [maxRows] at h
    exact Nat.le_trans (List.length_filter_le _ _) (maxRows_sound_allI (r := r) h hi)
  | .project r _, _, h, _, ⟨i, hi, rfl⟩ | .emit r _, _, h, _, ⟨i, hi, rfl⟩ => by
    simp only [maxRows] at h; simp only [List.length_map]; exact maxRows_sound_allI (r := r) h hi
  | .orderBy r _, _, h, _, ⟨i, hi, hp, _⟩ => by
    simp only [maxRows] at h; rw [hp.length_eq]; exact maxRows_sound_allI (r := r) h hi
  | .distinct r, _, h, _, ⟨i, hi, _, hd, hp⟩ => by
    simp only [maxRows] at h; rw [hp.length_eq]
    exact Nat.le_trans hd.length_le (maxRows_sound_allI (r := r) h hi)
  | .semi r _ _ _, _, h, _, ⟨i, _, hi, _, hp⟩ => by
    simp only [maxRows] at h; rw [hp.length_eq]
    exact Nat.le_trans (List.length_filter_le _ _) (maxRows_sound_allI (r := r) h hi)
  | .window r _ _ _, _, h, _, ⟨i, hi, s, hs, _, o, hp, ho⟩ => by
    simp only [maxRows] at h
    rw [hp.length_eq, windowRowsWith_length ho, hs.length_eq]
    exact maxRows_sound_allI (r := r) h hi
  | .fetch r _ cnt, n, h, _, ⟨i, hi, rfl⟩ => by
    cases cnt with
    | none =>
      simp only [maxRows] at h
      have := maxRows_sound_allI (t := t) (I := I) (cat := cat) h hi
      simp only [List.length_drop]; omega
    | some k =>
      cases hr : r.maxRows with
      | none =>
        simp only [maxRows, hr, Option.some.injEq] at h
        subst h; simp only [List.length_take]; exact Nat.min_le_left _ _
      | some m =>
        simp only [maxRows, hr, Option.some.injEq] at h
        subst h
        have := maxRows_sound_allI (t := t) (I := I) (cat := cat) hr hi
        simp only [List.length_take, List.length_drop]; omega
  | .cross a b, n, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [maxRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨na, ha, nb, hb, rfl⟩ := h
    rw [hp.length_eq, length_crossRows]
    exact Nat.mul_le_mul (maxRows_sound_allI ha hx) (maxRows_sound_allI hb hy)
  | .join a b .inner _, n, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [maxRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨na, ha, nb, hb, rfl⟩ := h
    rw [hp.length_eq]
    exact Nat.le_trans (List.length_filter_le _ _)
      (by rw [length_crossRows]; exact Nat.mul_le_mul (maxRows_sound_allI ha hx) (maxRows_sound_allI hb hy))
  | .join _ _ .left _, _, h, _, _ => by simp [maxRows] at h
  | .unionAll a b, n, h, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [maxRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨na, ha, nb, hb, rfl⟩ := h
    rw [hp.length_eq, List.length_append]
    exact Nat.add_le_add (maxRows_sound_allI ha hx) (maxRows_sound_allI hb hy)
  | .aggregate r gs _, n, h, _, ⟨i, hi, o, hp, ho⟩ => by
    simp only [maxRows] at h
    rw [hp.length_eq]
    unfold aggAllowedP at ho
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h; subst h
      simp only [hg, ite_true] at ho
      obtain ⟨_, rfl, _⟩ := ho; exact Nat.le_refl _
    · rename_i hg
      simp only [hg, Bool.false_eq_true, ite_false] at ho
      obtain ⟨ks, hks, ho⟩ := ho
      rw [← ho.length_eq]
      exact Nat.le_trans hks.length_le (by simpa using maxRows_sound_allI (r := r) h hi)
  | .unnest _ _, _, h, _, _ => by simp [maxRows] at h

/-! ## Measures -/

omit [Boxes.Ambient] in
theorem AVal.double_mem_null : AVal.double.Mem .null := by simp [AVal.Mem, AVal.double]

omit [Boxes.Ambient] in
theorem AVal.double_mem_float (c : Int) : AVal.double.Mem (.float c) := by
  simp [AVal.Mem, AVal.double, AVal.MemNum, Bound.mem_top]

omit [Boxes.Ambient] in
theorem contAllowedOf_kind {nb : Option (Int × Int × Int)} {v : Value} (h : contAllowedOf nb v) :
    v = .null ∨ ∃ c, v = .float c := by
  unfold contAllowedOf at h
  split at h
  · obtain ⟨c, rfl, -⟩ := h; exact .inr ⟨c, rfl⟩
  · exact .inl h

omit [Boxes.Ambient] in
theorem QuantInterp.kind {b : Behaviour} {num scale : Nat} {vs : List Value} {v : Value}
    (hb : b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF") (h : QuantInterp b num scale vs v) :
    v = .null ∨ ∃ c, v = .float c := by
  rcases hb with rfl | rfl | rfl
  · exact contAllowedOf_kind h
  · simp only [QuantInterp] at h
    rcases h with h | h
    · exact contAllowedOf_kind h
    · unfold contLinearExtra at h
      split at h
      · rcases h with rfl | rfl <;> exact .inr ⟨_, rfl⟩
      · exact h.elim
  · simp only [QuantInterp] at h
    rcases h with h | h
    · exact contAllowedOf_kind h
    · unfold contDiffExtra at h
      split at h
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact .inr ⟨_, rfl⟩
      · exact h.elim

/-- **A measure's value under an approximate table is in `Measure.absA`'s description**,
for the rows of a group described by `env` and `fs`: a double `SUM` or `AVG` some
double, a continuous quantile a double or NULL, a statistic anything, and every other
measure as the reference's (`Measure.abs_sound`, over the order of the group the
table took). -/
theorem Measure.absA_sound_approx {t : ProfileTable} (ht : t.Approx) {env : List AVal}
    {fs : List Fact} {grp : Relation} (hall : ∀ y ∈ grp, EnvMem env y ∧ FactsHold fs y)
    (m : Measure) (grouped : Bool) (hne : grouped = true → grp ≠ []) (rows : Option Nat)
    (hrows : ∀ n, rows = some n → grp.length ≤ n) {v : Value}
    (hv : m.AllowedP t Impl.lean grp v) : (m.absA env fs grouped rows true).Mem v := by
  obtain ⟨s, hp, hsort, hf⟩ := hv
  have hf := hf.resolve_right (ht.noAggExtra _ _)
  have halls : ∀ y ∈ s, EnvMem env y ∧ FactsHold fs y := fun y hy => hall y (hp.mem_iff.mp hy)
  have hnes : grouped = true → s ≠ [] := fun hg h0 =>
    hne hg (List.eq_nil_of_length_eq_zero (by rw [← hp.length_eq, h0]; rfl))
  have hrowss : ∀ n, rows = some n → s.length ≤ n := fun n hn => hp.length_eq ▸ hrows n hn
  -- Every measure the table does not interpret picks as the reference does, over `s`.
  have hpicks : m.fn.Picks (m.inputs s) v → (m.abs env fs grouped rows).Mem v := by
    intro hpk
    have hev : m.eval s = m.fn.apply (m.inputs s) := by
      by_cases hso : m.fn.sorts = true
      · have hm : s.mergeSort (sortLe m.sort) = s :=
          List.mergeSort_of_pairwise (ht.sorted (hsort hso))
        unfold Measure.eval
        split <;> simp_all [AggFn.sorts]
      · exact Measure.eval_eq (by simpa using hso) s
    have hm := Measure.abs_sound halls m grouped hnes rows hrowss
    rw [hev] at hm
    rcases hpk with h | ⟨_, hc, _⟩
    · rw [h]; exact hm
    · exact AVal.mem_of_canonV_eq hc hm
  -- A value exists where the group has one and nothing is filtered.
  have hval : (grouped && m.filter.isNone && !(m.arg.absD env fs).null) = true → m.inputs s ≠ [] := by
    intro hv
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hv
    exact Measure.inputs_ne_nil halls (hnes hv.1.1) hv.1.2 hv.2
  cases hfn : m.fn with
  | fsum | avg =>
    simp only [AggFn.AllowedChoice, hfn] at hf
    simp only [Measure.absA, hfn]
    split at hf
    · next h0 =>
      subst hf
      cases hb : (grouped && m.filter.isNone && !(m.arg.absD env fs).null)
      · simp [AVal.Mem]
      · exact absurd h0 (hval hb)
    · obtain ⟨_, _, c, _, rfl⟩ := hf
      simp [AVal.Mem, AVal.MemNum, Bound.mem_top]
  | quantile cont num scale =>
    cases cont with
    | false =>
      simp only [AggFn.AllowedChoice, hfn] at hf
      simp only [Measure.absA, hfn]
      exact hpicks (hfn ▸ hf)
    | true =>
      simp only [AggFn.AllowedChoice, hfn] at hf
      simp only [Measure.absA, hfn]
      split at hf
      · subst hf; exact AVal.double_mem_null
      · obtain ⟨b, hb, hq⟩ := hf
        rcases QuantInterp.kind (ht.quant b hb) hq with rfl | ⟨c, rfl⟩
        · exact AVal.double_mem_null
        · exact AVal.double_mem_float c
  | var _ _ | cov _ | corr => simp only [Measure.absA, hfn]; exact AVal.mem_top v
  | _ =>
    simp only [AggFn.AllowedChoice, hfn] at hf
    simp only [Measure.absA, hfn]
    exact hpicks (hfn ▸ hf)

/-! ## Facts -/

/-- A row of an aggregate's output under `t`: a group key and the measures' values
over the group's rows, as `mem_aggOrderAllowed` gives one of the reference's. -/
theorem mem_aggAllowedP {t : ProfileTable} {gs : List Expr} {ms : List Measure} {rows out : Relation}
    {row : Row} (h : aggAllowedP t Impl.lean gs ms rows out) (hr : row ∈ out) :
    ∃ k vs grp, row = k ++ vs ∧ Forall2 (fun m v => m.AllowedP t Impl.lean grp v) ms vs ∧
      (∀ y ∈ grp, y ∈ rows) ∧ ((gs = [] ∧ k = []) ∨ ∃ x ∈ rows, k.canon = (groupKey gs x).canon) ∧
      (gs ≠ [] → grp ≠ []) ∧ grp.length ≤ rows.length := by
  unfold aggAllowedP at h
  split at h
  · next hg =>
    obtain ⟨vs, rfl, hv⟩ := h
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨[], row, rows, by simp, hv, fun _ hy => hy, .inl ⟨List.isEmpty_iff.mp hg, rfl⟩,
      fun hne => absurd (List.isEmpty_iff.mp hg) hne, Nat.le_refl _⟩
  · obtain ⟨ks, hks, h⟩ := h
    obtain ⟨k, hk, vs, rfl, hv⟩ := Forall2.mem_right h hr
    obtain ⟨_, hy, he⟩ := hks.class_mem hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine ⟨_, vs, _, rfl, hv, fun y hy => (List.mem_filter.mp hy).1, .inr ⟨x, hx, he⟩,
      fun _ => List.ne_nil_of_mem (a := x) (List.mem_filter.mpr ⟨hx, by simp [he]⟩),
      List.length_filter_le _ _⟩

/-- `MIN`, `MAX` and an integer `AVG` under `t` give the reference's value up to its
class: the table does not interpret them, and they do not depend on the order it
took. -/
theorem Measure.allowedP_canon {t : ProfileTable} (ht : t.Approx) {m : Measure} {grp : Relation}
    {v : Value} (hfn : m.fn = .min ∨ m.fn = .max ∨ m.fn = .iavg) (hv : m.AllowedP t Impl.lean grp v) :
    v.canonV = (m.eval grp).canonV := by
  obtain ⟨s, hp, -, hf⟩ := hv
  have hf := hf.resolve_right (ht.noAggExtra _ _)
  have ho : m.orderFree = true := by
    rcases hfn with h | h | h <;> simp [Measure.orderFree, AggFn.orderFree, AggFn.decomposable, h]
  have hs : m.fn.sorts = false := by rcases hfn with h | h | h <;> simp [AggFn.sorts, h]
  have hpk : m.fn.Picks (m.inputs s) v := by
    rcases hfn with h | h | h <;> simpa [AggFn.AllowedChoice, h] using hf
  rw [← Measure.eval_perm ho hp, Measure.eval_eq hs]
  rcases hpk with h | ⟨_, hc, _⟩
  · rw [h]
  · exact hc

/-- The measures' columns of an aggregate's row under `t`, for `aggFacts_sound_ofP`. -/
theorem aggColP {t : ProfileTable} (ht : t.Approx) {ms : List Measure} {grp : Relation} {k : Row}
    {vs : List Value} (hv : Forall2 (fun m v => m.AllowedP t Impl.lean grp v) ms vs) :
    ∀ i (m : Measure), ms[i]? = some m → (m.fn = .min ∨ m.fn = .max ∨ m.fn = .iavg) →
      ((k ++ vs).getD (k.length + i) .null).canonV = (m.eval grp).canonV := by
  intro i m hm hfn
  rw [getD_append_right']
  rcases hv.getElem? i with ⟨a, v, ha, hb, hr⟩ | ⟨ha, _⟩
  · rw [hm] at ha; cases ha
    simp only [List.getD_eq_getElem?_getD, hb, Option.getD_some]
    exact Measure.allowedP_canon ht hfn hr
  · rw [hm] at ha; cases ha

omit [Boxes.Ambient] in
/-- `pairFacts` relates only `MIN`, `MAX` and integer `AVG`. -/
theorem pairFacts_fns {ci cj : Nat} {mi mj : Measure} (h : pairFacts ci cj mi mj ≠ []) :
    (mi.fn = .min ∨ mi.fn = .max ∨ mi.fn = .iavg) ∧ (mj.fn = .min ∨ mj.fn = .max ∨ mj.fn = .iavg) := by
  unfold pairFacts at h
  split at h
  · exact absurd rfl h
  · split at h
    · next h2 => exact ⟨.inl h2.1, .inr (.inl h2.2)⟩
    · split at h
      · next h3 => exact ⟨.inl h3.1, .inr (.inr h3.2)⟩
      · split at h
        · next h4 => exact ⟨.inr (.inl h4.1), .inr (.inr h4.2)⟩
        · exact absurd rfl h

/-- `aggFacts_sound_of`, from the columns of `MIN`, `MAX` and integer `AVG` only. -/
theorem aggFacts_sound_ofP {g : Nat} {ms : List Measure} {grp : Relation} {row : Row}
    (col : ∀ i (m : Measure), ms[i]? = some m → (m.fn = .min ∨ m.fn = .max ∨ m.fn = .iavg) →
      (row.getD (g + i) .null).canonV = (m.eval grp).canonV) :
    FactsHold (aggFacts g ms) row := by
  intro f hf
  simp only [aggFacts, List.mem_flatMap, List.mem_range] at hf
  obtain ⟨i, _, j, _, hf⟩ := hf
  split at hf
  · rename_i mi mj hmi hmj
    have hs := pairFacts_fns (List.ne_nil_of_mem hf)
    exact pairFacts_sound (col i mi hmi hs.1) (col j mj hmj hs.2) f hf
  · simp at hf

/-- `winFacts_sound` for the window functions' values under `t`: only `LAG` and `LEAD`
have facts, and their values are the reference's. -/
theorem winFacts_soundP {t : ProfileTable} {part : List Nat} {sort : List SortKey} {strict : Bool}
    {n : Nat} {fns : List WinFn} {b a : List Row} {x : Row} (hx : x.length = n)
    (hf : ∀ f ∈ fns, f.refsLt n = true) {vs : List Value}
    (hv : Forall2 (fun f v => f.AllowedP t (b.filter (samePart part x)) x (a.filter (samePart part x)) v)
      fns vs)
    (hb : ∀ y ∈ b, sortLe sort y x = true) (ha : ∀ y ∈ a, sortLe sort x y = true)
    (hdist : strict = true → ∀ y, (y ∈ b ∨ y ∈ a) → samePart part x y = true →
      keyOf (part ++ sort.map (·.col)) y ≠ keyOf (part ++ sort.map (·.col)) x) :
    FactsHold (winFacts part sort strict n fns) (x ++ vs) := by
  intro g hg
  simp only [winFacts, List.mem_flatMap] at hg
  obtain ⟨⟨f, t'⟩, hft, hg⟩ := hg
  have hget := List.mem_zipIdx_iff_getElem?.mp hft
  obtain ⟨v, hvt, hfv⟩ : ∃ v, vs[t']? = some v ∧ WinFn.AllowedP t (b.filter (samePart part x)) x
      (a.filter (samePart part x)) f v := by
    rcases Forall2.getElem? hv t' with ⟨f', v, hf', hvt, hfv⟩ | ⟨hn, -⟩
    · rw [hget] at hf'; cases hf'; exact ⟨v, hvt, hfv⟩
    · rw [hget] at hn; cases hn
  have hfa : WinFn.Allowed (b.filter (samePart part x)) x (a.filter (samePart part x)) f v := by
    cases f with
    | agg => simp [winFact] at hg
    | _ => simpa [WinFn.AllowedP, WinFn.Allowed] using hfv
  refine winFact_sound (hf f (List.mem_of_getElem? hget))
    (fun i hi => getD_append_left' (hx ▸ hi)) ?_ hb ha hdist g hg
  rw [← hx, getD_append_right']
  simpa [List.getD_eq_getElem?_getD, hvt] using hfa

/-- **The facts hold on every row of every result an approximate table allows.** -/
theorem Rel.facts_sound_allI {t : ProfileTable} (hap : t.Approx) {cat : Catalog} (hcat : cat.WF)
    {F : String → List Fact} (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI t cat) :
    ∀ {r : Rel}, r.WF cat → ∀ {out : Relation}, r.AllowedI t Impl.lean cat out →
      ∀ row ∈ out, FactsHold (r.facts cat F T) row
  | .read tb, _, _, h, row, hr => hF tb row (h.mem_iff.mp hr)
  | .values _ _, _, _, _, _, _ => fun f hf => by simp [Rel.facts] at hf
  | .filter r c, hwf, _, ⟨i, hi, rfl⟩, row, hr => by
      rw [List.mem_filter] at hr
      exact (facts_sound_allI hap hcat hF hT hwf.1 hi row hr.1).append (c.factsOf_sound hr.2)
  | .project r es, hwf, _, ⟨i, hi, rfl⟩, row, hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have hlen := Rel.AllowedI.arity hcat hwf.1 hi x hx
      have hfx := facts_sound_allI hap hcat hF hT hwf.1 hi x hx
      have hpre : ∀ i < r.arity cat, (x ++ es.map (·.eval x)).getD i .null = x.getD i .null :=
        fun i hi => getD_append_left' (hlen ▸ hi)
      simp only [Rel.facts]
      refine FactsHold.append ?_ (linFacts_sound hpre _ es fun k hk => ?_)
      · intro g hg
        simp only [List.mem_flatMap, List.mem_filter] at hg
        obtain ⟨f, ⟨hf, hfr⟩, hg⟩ := hg
        exact Fact.rename_holds_inRange (fun i hi p hp => copyCols_getD hlen hi hp) hfr (hfx f hf) g hg
      · rw [← hlen, getD_append_right']
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  | .emit r m, hwf, _, ⟨i, hi, rfl⟩, row, hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact (facts_sound_allI hap hcat hF hT hwf.1 hi x hx).rename fun i p hp => positions_getD hp
  | .cross a b, hwf, _, ⟨x, y, hx, hy, h⟩, row, hr => by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp (h.mem_iff.mp hr)
      have hlen := Rel.AllowedI.arity hcat hwf.1 hx u hu
      simp only [Rel.facts]
      exact ((facts_sound_allI hap hcat hF hT hwf.1 hx u hu).prefix fun i hi => getD_append_left' (hlen ▸ hi)).append
        ((facts_sound_allI hap hcat hF hT hwf.2 hy v hv).shift fun i => hlen ▸ getD_append_right' i)
  | .join a b .inner on, hwf, _, ⟨x, y, hx, hy, h⟩, row, hr => by
      obtain ⟨hc, ht⟩ := List.mem_filter.mp (h.mem_iff.mp hr)
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp hc
      have hlen := Rel.AllowedI.arity hcat hwf.1 hx u hu
      simp only [Rel.facts]
      exact (((facts_sound_allI hap hcat hF hT hwf.1 hx u hu).prefix fun i hi => getD_append_left' (hlen ▸ hi)).append
        ((facts_sound_allI hap hcat hF hT hwf.2.1 hy v hv).shift fun i => hlen ▸ getD_append_right' i)).append
        (on.factsOf_sound ht)
  | .join a b .left on, hwf, _, ⟨x, y, hx, hy, h⟩, row, hr => by
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp (h.mem_iff.mp hr)
      have hlen := Rel.AllowedI.arity hcat hwf.1 hx u hu
      have hfx := facts_sound_allI hap hcat hF hT hwf.1 hx u hu
      simp only [Rel.facts]
      unfold leftJoinRow at h
      simp only [] at h
      split at h
      · simp only [List.mem_singleton] at h
        subst h
        exact ((hfx.prefix fun i hi => getD_append_left' (hlen ▸ hi)).append
          (FactsHold.shift_nulls fun i => by
            rw [← hlen, getD_append_right']
            simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl)).append
          (FactsHold.rightOf_nulls fun i hi => getD_pad_null (hlen ▸ hi))
      · simp only [List.mem_filter, List.mem_map] at h
        obtain ⟨⟨v, hv, rfl⟩, ht⟩ := h
        exact ((hfx.prefix fun i hi => getD_append_left' (hlen ▸ hi)).append
          (((facts_sound_allI hap hcat hF hT hwf.2.1 hy v hv).filter _).shift
            fun i => hlen ▸ getD_append_right' i)).append
          fun f hf => on.factsOf_sound ht f (List.mem_filter.mp hf).1
  | .fetch r _ cnt, hwf, _, ⟨i, hi, rfl⟩, row, hr => by
      have := facts_sound_allI hap hcat hF hT (r := r) hwf hi
      cases cnt with
      | none => exact this row (List.mem_of_mem_drop hr)
      | some _ => exact this row (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  | .semi a _ _ _, hwf, _, ⟨x, _, hx, _, h⟩, row, hr =>
      facts_sound_allI hap hcat hF hT hwf.1 hx row (List.mem_filter.mp (h.mem_iff.mp hr)).1
  | .orderBy r _, hwf, _, ⟨i, hi, h, _⟩, row, hr =>
      facts_sound_allI hap hcat hF hT (r := r) hwf.1 hi row (h.mem_iff.mp hr)
  | .distinct r, hwf, _, ⟨i, hi, _, hd, h⟩, row, hr => by
      obtain ⟨y, hy, he⟩ := hd.class_mem (h.mem_iff.mp hr)
      intro f hf
      obtain ⟨hf, hs⟩ := List.mem_filter.mp hf
      exact Fact.holds_of_canon hs he (facts_sound_allI hap hcat hF hT (r := r) hwf hi y hy f hf)
  | .aggregate _ gs ms, _, _, ⟨_, _, _, h, ho⟩, row, hr => by
      obtain ⟨k, vs, grp, rfl, hv, _, hk, _⟩ := mem_aggAllowedP ho (h.mem_iff.mp hr)
      have hkl : k.length = gs.length := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨x, _, he⟩
        · rfl
        · rw [Row.length_of_canon he]; simp [groupKey]
      simp only [Rel.facts]
      exact aggFacts_sound_ofP (hkl ▸ aggColP hap hv)
  | .unnest _ _, _, _, _, _, _ => fun f hf => by simp [Rel.facts] at hf
  | .unionAll a b, hwf, _, ⟨x, y, hx, hy, h⟩, row, hr => by
      intro f hf
      simp only [Rel.facts, List.mem_filter, List.contains_iff_mem] at hf
      rcases List.mem_append.mp (h.mem_iff.mp hr) with h | h
      · exact facts_sound_allI hap hcat hF hT hwf.1 hx row h f hf.1
      · exact facts_sound_allI hap hcat hF hT hwf.2.1 hy row h f hf.2
  | .window r part sort _, hwf, _, ⟨i, hi, s, hp, hs, o, h, ho⟩, row, hr => by
      obtain ⟨b, x, a, vs, he, rfl, hv, hb, ha, hin⟩ := mem_windowRowsP_sorted (hap.sorted hs) ho (h.mem_iff.mp hr)
      have hx := hp.mem_iff.mp (hin x (.inl rfl))
      have hlen := Rel.AllowedI.arity hcat hwf.1 hi x hx
      simp only [Rel.facts]
      refine ((facts_sound_allI hap hcat hF hT hwf.1 hi x hx).prefix fun i hi => getD_append_left' (hlen ▸ hi)).append
        (winFacts_soundP hlen hwf.2.2.2 hv hb ha fun hT' y hy _ => ?_)
      -- With a key, rows at different positions of the sorted input differ on it.
      have hk := (hT _ _ _ hT' hwf.1 hi).perm hp.symm fun h => Ne.symm h
      unfold KeyOn at hk
      rw [he, List.pairwise_append, List.pairwise_cons] at hk
      rcases hy with hy | hy
      · exact hk.2.2 y hy x (by simp)
      · exact Ne.symm (hk.2.1.1 y hy)

end Substrait
