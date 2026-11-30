import Sverify.Analysis.ApproxGuards
import Sverify.Analysis.ProfileImpl

/-!
# Guard elimination through a lowering (#2539 C2b)

`Rel.AllowedI.evalI` (C2) runs a plan with faithful functions and gets Lean's results
where every issue on a table's results is assumed. A lowering also rewrites the plan's
expressions (`Rel.mapExprs f`): `Rel.AllowedI.mapExprs` is the same theorem for a
lowered plan run with functions `J`, where `f` computes each expression's value with
`J` on every row where the expression raises no unassumed issue (`Expr.MapExact`).
`Rel.AllowedI.evalI` is its instance `f = id` (`Rel.AllowedI.evalI'`).

Each engine's lowering states `Expr.MapExact` (C3, ruling 334): its entries are guards
that evaluate their native operation where they do not raise, or compute the reference's
value.
-/

namespace Substrait

variable [Boxes.Ambient]

/-! ## The hypothesis on the lowering -/

/-- **`f` is exact on `es` with the functions `J`**: each mapped expression gives, with
`J`, the expression's value with Lean's functions on every row where the expression
raises no unassumed issue. -/
def Expr.MapExact (f : Expr → Expr) (J : Impl) (es : List Expr) : Prop :=
  ∀ e ∈ es, ∀ row, (∀ p ∈ e.issues row, p.1.assumed = true) → (f e).eval row J = e.eval row

theorem Expr.MapExact.sub {f : Expr → Expr} {J : Impl} {es es' : List Expr}
    (h : Expr.MapExact f J es) (hs : ∀ e ∈ es', e ∈ es) : Expr.MapExact f J es' :=
  fun e he => h e (hs e he)

/-- Faithful functions are exact without a lowering. -/
theorem Expr.mapExact_id {I : Impl} (hI : I.Faithful) (es : List Expr) : Expr.MapExact id I es :=
  fun _ _ _ h => Expr.evalI_eq_of hI h

/-- A `SUM`'s result digits (`Measure.sumDigits`) count only where `t` gives an aggregate
an extra behaviour (`AggExtra`): `f` keeps them, or `t` gives none. The identity keeps
them, and an approximate table gives none (`ProfileTable.Approx.noAggExtra`). -/
def Measure.DigitsKept (t : ProfileTable) (f : Expr → Expr) : Prop :=
  (∀ m : Measure, (m.mapExpr f).sumDigits = m.sumDigits) ∨ ∀ fn q vs, ¬AggExtra t fn q vs

theorem Measure.digitsKept_id (t : ProfileTable) : Measure.DigitsKept t id :=
  .inl fun m => by rw [Measure.mapExpr_id]

/-! ## Rows -/

theorem leftJoinRow_mapExpr {J : Impl} {on on' : Expr} {n : Nat} {ys : Relation} {x : Row}
    (h : ∀ y ∈ ys, on'.eval (x ++ y) J = on.eval (x ++ y)) :
    leftJoinRow on' n ys x J = leftJoinRow on n ys x := by
  have : ((ys.map (x ++ ·)).filter fun row => (on'.eval row J).isTrue) =
      (ys.map (x ++ ·)).filter fun row => (on.eval row).isTrue :=
    List.filter_congr fun row hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      rw [h y hy]
  simp only [leftJoinRow, this]

theorem hasMatch_mapExpr {J : Impl} {on on' : Expr} {x : Row} :
    ∀ {ys : Relation}, (∀ y ∈ ys, on'.eval (x ++ y) J = on.eval (x ++ y)) →
      hasMatch on' ys x J = hasMatch on ys x
  | [], _ => rfl
  | y :: ys, h => by
    have ih := hasMatch_mapExpr (ys := ys) fun z hz => h z (by simp [hz])
    simp only [hasMatch, List.any_cons] at ih ⊢
    rw [h y (by simp), ih]

/-! ## Aggregates -/

/-- A mapped measure aggregates the measure's values, where `f` gives its argument's and
filter's values. -/
theorem Measure.inputs_mapExpr {f : Expr → Expr} {J : Impl} {m : Measure} {rows : Relation}
    (h : ∀ row ∈ rows, ∀ e ∈ m.exprs, (f e).eval row J = e.eval row) :
    (m.mapExpr f).inputs rows J = m.inputs rows := by
  have hkept : (m.mapExpr f).kept rows J = m.kept rows := by
    cases hc : m.filter with
    | none => simp [Measure.kept, Measure.mapExpr, hc]
    | some c =>
      simp only [Measure.kept, Measure.mapExpr, hc, Option.map_some]
      exact List.filter_congr fun row hr => by
        rw [h row hr c (by simp [Measure.exprs, hc])]
  have hsub : ∀ row ∈ m.kept rows, row ∈ rows := fun row hr => by
    unfold Measure.kept at hr; split at hr
    · exact hr
    · exact (List.mem_filter.mp hr).1
  rw [Measure.inputs, Measure.inputs, hkept]
  simp only [Measure.mapExpr]
  rw [List.map_congr_left fun row hr => h row (hsub row hr) m.arg (by simp [Measure.exprs])]
  rfl

theorem AggFn.allowedP_digitsKept {t : ProfileTable} {f : Expr → Expr} (hq : Measure.DigitsKept t f)
    {m : Measure} {vs : List Value} {v : Value} (h : m.fn.AllowedP t (m.mapExpr f).sumDigits vs v) :
    m.fn.AllowedP t m.sumDigits vs v := by
  rcases hq with hq | hq
  · rwa [hq m] at h
  · exact h.imp_right fun he => absurd he (hq _ _ _)

omit [Boxes.Ambient] in
/-- `Forall2` over a mapped list, back to the list. -/
theorem Forall2.of_map_left {α β : Type} {R : α → β → Prop} {S : α → β → Prop} {g : α → α} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R (g a) b → S a b) →
      Forall2 R (l.map g) l' → Forall2 S l l'
  | [], _, _, .nil => .nil
  | _ :: _, _, h, .cons hab t =>
    .cons (h _ List.mem_cons_self _ hab) (of_map_left (fun a ha => h a (List.mem_cons_of_mem _ ha)) t)

/-- An aggregate `t` allows for the mapped keys and measures with functions `J` is one it
allows for the keys and measures with Lean's, where `f` gives their values on the input. -/
theorem aggAllowedP_mapExprs {t : ProfileTable} {J : Impl} {f : Expr → Expr}
    (hq : Measure.DigitsKept t f) {gs : List Expr} {ms : List Measure} {rows o : Relation}
    (h : ∀ row ∈ rows, ∀ e ∈ gs ++ ms.flatMap Measure.exprs, (f e).eval row J = e.eval row)
    (ha : aggAllowedP t J (gs.map f) (ms.map (Measure.mapExpr f)) rows o) :
    aggAllowedP t Impl.lean gs ms rows o := by
  have hk : ∀ row ∈ rows, groupKey (gs.map f) row J = groupKey gs row := fun row hr => by
    simp only [groupKey, List.map_map]
    exact List.map_congr_left fun g hg => h row hr g (List.mem_append_left _ hg)
  have hm : ∀ m ∈ ms, ∀ sub : Relation, (∀ row ∈ sub, row ∈ rows) → ∀ v,
      (m.mapExpr f).AllowedP t J sub v → m.AllowedP t Impl.lean sub v := by
    intro m hm sub hsub v ⟨s, hp, hs, hf⟩
    refine ⟨s, hp, hs, AggFn.allowedP_digitsKept hq ?_⟩
    rw [← Measure.inputs_mapExpr (f := f) (J := J) fun row hr e he =>
      h row (hsub row (hp.mem_iff.mp hr)) e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, he⟩))]
    exact hf
  unfold aggAllowedP at ha ⊢
  have he : (gs.map f).isEmpty = gs.isEmpty := by cases gs <;> rfl
  rw [he] at ha
  split at ha
  · next hg =>
    obtain ⟨vs, rfl, hv⟩ := ha
    simp only [hg, ite_true]
    exact ⟨vs, rfl, Forall2.of_map_left (fun m hmm v hmv => hm m hmm rows (fun _ h => h) v hmv) hv⟩
  · next hg =>
    simp only [hg, Bool.false_eq_true, ite_false]
    obtain ⟨ks, hks, hko⟩ := ha
    have hmap : rows.map (fun row => groupKey (gs.map f) row J) = rows.map (groupKey gs) :=
      List.map_congr_left hk
    have hgr : ∀ k, groupRows (gs.map f) rows k J = groupRows gs rows k := fun k =>
      List.filter_congr fun row hr => by rw [hk row hr]
    refine ⟨ks, hmap ▸ hks, Forall2.weaken (fun k row ⟨vs, he, hv⟩ => ⟨vs, he, ?_⟩) hko⟩
    rw [hgr k] at hv
    exact Forall2.of_map_left (fun m hmm v hmv => hm m hmm _
      (fun _ hr => (List.mem_filter.mp hr).1) v hmv) hv

/-! ## Plans -/

/-- **Guard elimination through a lowering** (#2539 C2b): where every issue that can
happen on a result `t` allows (`Rel.HasIssueAllI`) is assumed, and `f` is exact with
`J` on the plan's expressions, a result `t` allows for the lowered plan with functions
`J` is one it allows for the plan with Lean's. -/
theorem Rel.AllowedI.mapExprs {t : ProfileTable} {J : Impl} {f : Expr → Expr}
    (hq : Measure.DigitsKept t f) {cat : Catalog} :
    ∀ {u : Bool} {r : Rel}, r.looseSubI = true →
      (∀ p, r.HasIssueAllI t cat u p → p.1.assumed = true) → Expr.MapExact f J r.mappedExprs →
      ∀ {out : Relation}, (r.mapExprs f).AllowedI t J cat out → r.AllowedI t Impl.lean cat out
  | _, .read _, _, _, _, _, h | _, .values _ _, _, _, _, _, h => h
  | _, .unnest _ _, hs, _, _, _, _ | _, .distinct _, hs, _, _, _, _ => by simp [looseSubI] at hs
  | _, .filter r c, hs, h, hx, _, ⟨i, hi, rfl⟩ => by
    have hi' := AllowedI.mapExprs hq (u := true) (r := r) hs (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_cons_of_mem _ he) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI (r := r) hs hi'
    refine ⟨i, hi', List.filter_congr fun row hr => ?_⟩
    rw [hx c List.mem_cons_self row fun p hp => h p (.inr (.inl ⟨i', hl, row, hsub row hr, hp⟩))]
  | u, .project r es, hs, h, hx, _, ⟨i, hi, rfl⟩ => by
    have hi' := AllowedI.mapExprs hq (u := u) (r := r) hs (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_append_right _ he) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI_if (r := r) hs u hi'
    refine ⟨i, hi', List.map_congr_left fun row hr => congrArg (row ++ ·) ?_⟩
    rw [List.map_map]
    exact List.map_congr_left fun e he => hx e (List.mem_append_left _ he) row fun p hp =>
      h p (.inr (.inl ⟨i', hl, row, hsub row hr, e, he, hp⟩))
  | u, .emit r _, hs, h, hx, _, ⟨i, hi, rfl⟩ =>
    ⟨i, AllowedI.mapExprs hq (u := u) (r := r) hs h hx hi, rfl⟩
  | u, .fetch r _ _, hs, h, hx, _, ⟨i, hi, ho⟩ =>
    ⟨i, AllowedI.mapExprs hq (u := u) (r := r) hs h hx hi, ho⟩
  | u, .orderBy r _, hs, h, hx, _, ⟨i, hi, hp, hso⟩ =>
    ⟨i, AllowedI.mapExprs hq (u := u) (r := r) hs h hx hi, hp, hso⟩
  | u, .window r _ _ _, hs, h, hx, _, ⟨i, hi, rest⟩ =>
    ⟨i, AllowedI.mapExprs hq (u := u) (r := r) hs (fun p hp => h p (.inl hp)) hx hi, rest⟩
  | u, .cross a b, hs, h, hx, _, ⟨x, y, hx', hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    exact ⟨x, y, AllowedI.mapExprs hq (u := u) hs.1 (fun p hp => h p (.inl hp))
        (hx.sub fun e he => List.mem_append_left _ he) hx',
      AllowedI.mapExprs hq (u := u) hs.2 (fun p hp => h p (.inr hp))
        (hx.sub fun e he => List.mem_append_right _ he) hy, hp⟩
  | u, .unionAll a b, hs, h, hx, _, ⟨x, y, hx', hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    exact ⟨x, y, AllowedI.mapExprs hq (u := u) hs.1 (fun p hp => h p (.inl hp))
        (hx.sub fun e he => List.mem_append_left _ he) hx',
      AllowedI.mapExprs hq (u := u) hs.2 (fun p hp => h p (.inr hp))
        (hx.sub fun e he => List.mem_append_right _ he) hy, hp⟩
  | _, .join a b .inner on, hs, h, hx, _, ⟨x, y, hx', hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hxa := AllowedI.mapExprs hq (u := true) hs.1 (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he)) hx'
    have hyb := AllowedI.mapExprs hq (u := true) hs.2 (fun p hp => h p (.inr (.inl hp)))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ he)) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1 hxa
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hyb
    refine ⟨x, y, hxa, hyb, ?_⟩
    have heq : (crossRows x y).filter (fun row => ((f on).eval row J).isTrue) =
        (crossRows x y).filter (fun row => (on.eval row).isTrue) :=
      List.filter_congr fun row hr => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossRows.mp hr
        rw [hx on List.mem_cons_self _ fun p hp =>
          h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))]
    rw [heq] at hp
    exact hp
  | _, .join a b .left on, hs, h, hx, _, ⟨x, y, hx', hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hxa := AllowedI.mapExprs hq (u := true) hs.1.1 (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he)) hx'
    have hyb := AllowedI.mapExprs hq (u := true) hs.2 (fun p hp => h p (.inr (.inl hp)))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ he)) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1.1 hxa
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hyb
    refine ⟨x, y, hxa, hyb, ?_⟩
    have heq : (x.flatMap fun row => leftJoinRow (f on) ((b.mapExprs f).arity cat) y row J) =
        x.flatMap fun row => leftJoinRow on (b.arity cat) y row := by
      rw [Rel.arity_mapExprs]
      exact flatMap_congr fun u hu => leftJoinRow_mapExpr fun v hv =>
        hx on List.mem_cons_self _ fun p hp =>
          h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))
    rw [heq] at hp
    exact hp
  | _, .semi a b anti on, hs, h, hx, _, ⟨x, y, hx', hy, hp⟩ => by
    simp only [looseSubI, Bool.and_eq_true] at hs
    have hxa := AllowedI.mapExprs hq (u := true) hs.1 (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he)) hx'
    have hyb := AllowedI.mapExprs hq (u := true) hs.2 (fun p hp => h p (.inr (.inl hp)))
      (hx.sub fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ he)) hy
    obtain ⟨x', hlx, hsx⟩ := sub_looseI hs.1 hxa
    obtain ⟨y', hly, hsy⟩ := sub_looseI hs.2 hyb
    refine ⟨x, y, hxa, hyb, ?_⟩
    have heq : (x.filter fun row => hasMatch (f on) y row J != anti) =
        x.filter fun row => hasMatch on y row != anti :=
      List.filter_congr fun u hu => by
        rw [hasMatch_mapExpr fun v hv => hx on List.mem_cons_self _ fun p hp =>
          h p (.inr (.inr (.inl ⟨x', hlx, y', hly, u, hsx u hu, v, hsy v hv, hp⟩)))]
    rw [heq] at hp
    exact hp
  | u, .aggregate r gs ms, hs, h, hx, _, ⟨i, hi, o, hp, ho⟩ => by
    have hi' := AllowedI.mapExprs hq (u := u) (r := r) hs (fun p hp => h p (.inl hp))
      (hx.sub fun e he => List.mem_append_right _ he) hi
    obtain ⟨i', hl, hsub⟩ := sub_looseI_if (r := r) hs u hi'
    exact ⟨i, hi', o, hp, aggAllowedP_mapExprs hq (fun row hr e he =>
      hx e (List.mem_append_left _ he) row fun p hp =>
        h p (.inr (.inl ⟨i', hl, row, hsub row hr, e, he, hp⟩))) ho⟩

/-- `Rel.AllowedI.evalI` is the instance without a lowering. -/
example {t : ProfileTable} {I : Impl} (hI : I.Faithful) {cat : Catalog} {u : Bool} {r : Rel}
    (hs : r.looseSubI = true) (h : ∀ p, r.HasIssueAllI t cat u p → p.1.assumed = true)
    {out : Relation} (ho : r.AllowedI t I cat out) : r.AllowedI t Impl.lean cat out :=
  Rel.AllowedI.mapExprs (Measure.digitsKept_id t) hs h (Expr.mapExact_id hI _)
    (by rwa [Rel.mapExprs_id])

end Substrait
