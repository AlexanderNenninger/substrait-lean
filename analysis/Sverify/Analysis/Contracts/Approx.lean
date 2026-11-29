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

end Substrait
