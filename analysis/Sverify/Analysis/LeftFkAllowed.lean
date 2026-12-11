import Sverify.Analysis.LeftFk
import Sverify.Analysis.KeysAllowed

/-!
# A LEFT JOIN on a foreign key, over every allowed result (M3, ruling 382)

`LeftFk.lean` proves the foreign-key rewrite (`Rel.fkLeft`) on every order
(`Rel.OrderAllowed`). An origin and a cover read a column's values, and an
aggregate's group columns, never an open measure's value, so the same proofs
hold on every result the reference allows (`Rel.Allowed`): the match test
reads the analysis with window keys sound there (`Rel.aeval_sound_allowedSz`).
`contract_sound_allowed_fk` is the contract over every allowed result, with
window keys and foreign keys.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- A non-NULL value of column `i` of every allowed result is, up to canonical
codes, a value of the table column. -/
def OriginOkAllowed (cat : Catalog) (r : Rel) : Prop :=
  ∀ {i t c}, r.originS cat i = some (t, c) → ∀ {out : Relation}, r.Allowed cat out →
    ∀ x ∈ out, x.getD i .null ≠ .null →
      ∃ y ∈ (cat t).rows, (y.getD c .null).canonV = (x.getD i .null).canonV

/-- Every non-NULL value of the table column is, up to canonical codes, in
column `j` of every allowed result. -/
def CoverOkAllowed (cat : Catalog) (r : Rel) : Prop :=
  ∀ {j t p}, r.cover cat j = some (t, p) → ∀ {out : Relation}, r.Allowed cat out →
    ∀ y ∈ (cat t).rows, y.getD p .null ≠ .null →
      ∃ z ∈ out, (z.getD j .null).canonV = (y.getD p .null).canonV

theorem Rel.originS_sound_allowed {cat : Catalog} (hcat : cat.WF) :
    ∀ {r : Rel}, r.WF cat → OriginOkAllowed cat r
  | .read _, _ => fun h out hout x hx _ => by
      simp only [originS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x, hout.mem_iff.mp hx, rfl⟩
  | .filter r _, hwf => fun h out ⟨i, hi, hout⟩ x hx hn => by
      subst hout
      rw [List.mem_filter] at hx
      exact originS_sound_allowed hcat hwf.1 h hi x hx.1 hn
  | .fetch r _ _, hwf => fun h out ⟨i, hi, hout⟩ x hx hn => by
      subst hout
      have hx' : x ∈ i := by
        split at hx
        · exact List.mem_of_mem_drop hx
        · exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      exact originS_sound_allowed hcat (r := r) hwf h hi x hx' hn
  | .orderBy r _, hwf => fun h out ⟨i, hi, hp, _⟩ x hx hn =>
      originS_sound_allowed hcat hwf.1 h hi x (hp.mem_iff.mp hx) hn
  | .distinct r, hwf => fun h out ⟨i, hi, d, hd, hp⟩ x hx hn => by
      obtain ⟨y, hy, hxy, _⟩ := hd.2.1 x (hp.mem_iff.mp hx)
      have hc := getD_canonV_of_canon hxy
      have hyn : y.getD _ .null ≠ .null := Value.ne_null_of_canonV (hc _).symm hn
      obtain ⟨w, hw, hwy⟩ := originS_sound_allowed hcat (r := r) hwf h hi y hy hyn
      exact ⟨w, hw, hwy.trans (hc _).symm⟩
  | .project r es, hwf => fun h out ⟨i, hi, hout⟩ x hx hn => by
      rename_i i0 _ _ _
      subst hout
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
      have hl := Rel.allowed_arity hcat hwf.1 hi row hrow
      simp only [originS] at h
      split at h
      · rename_i hlt
        rw [getD_append_left' (by omega)] at hn ⊢
        exact originS_sound_allowed hcat hwf.1 h hi row hrow hn
      · rename_i hlt
        obtain ⟨d, rfl⟩ : ∃ d, i0 = row.length + d := ⟨i0 - row.length, by omega⟩
        rw [← hl, Nat.add_sub_cancel_left] at h
        rw [getD_append_right'] at hn ⊢
        cases hg : es[d]? with
        | none => simp [hg] at h
        | some e =>
          cases e with
          | field j =>
            simp only [hg] at h
            have he : (es.map (·.eval row)).getD d .null = row.getD j .null := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_map, hg, Expr.eval]
            rw [he] at hn ⊢
            exact originS_sound_allowed hcat hwf.1 h hi row hrow hn
          | _ => simp [hg] at h
  | .emit r m, hwf => fun h out ⟨i, hi, hout⟩ x hx hn => by
      rename_i i0 _ _ _
      subst hout
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
      simp only [originS] at h
      cases hm : m[i0]? with
      | none => simp [hm] at h
      | some j =>
        simp only [hm, Option.bind_some] at h
        have he : (m.map (row.getD · .null)).getD i0 .null = row.getD j .null := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, hm]
        rw [he] at hn ⊢
        exact originS_sound_allowed hcat hwf.1 h hi row hrow hn
  | .values _ _, _ | .unnest _ _, _ | .cross _ _, _ | .join _ _ _ _, _ | .unionAll _ _, _
  | .window _ _ _ _, _ | .semi _ _ _ _, _ | .aggregate _ _ _, _ => fun h => by simp [originS] at h


theorem Rel.cover_sound_allowed {cat : Catalog} (hcat : cat.WF) :
    ∀ {r : Rel}, r.WF cat → CoverOkAllowed cat r
  | .read _, _ => fun h out hout y hy _ => by
      simp only [cover, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨y, hout.mem_iff.mpr hy, rfl⟩
  | .orderBy r _, hwf => fun h out ⟨i, hi, hp, _⟩ y hy hn => by
      obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat hwf.1 h hi y hy hn
      exact ⟨z, hp.mem_iff.mpr hz, he⟩
  | .distinct r, hwf => fun h out ⟨i, hi, d, hd, hp⟩ y hy hn => by
      obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat (r := r) hwf h hi y hy hn
      obtain ⟨w, hw, hwz⟩ := hd.2.2 z hz
      exact ⟨w, hp.mem_iff.mpr hw, (getD_canonV_of_canon hwz _).trans he⟩
  | .project r es, hwf => fun h out ⟨i, hi, hout⟩ y hy hn => by
      subst hout
      rename_i j _ _ _
      simp only [cover] at h
      split at h
      · rename_i hj
        obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat hwf.1 h hi y hy hn
        refine ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
        rw [getD_append_left' (by rw [Rel.allowed_arity hcat hwf.1 hi z hz]; exact hj), he]
      · rename_i hj
        cases hg : es[j - r.arity cat]? with
        | none => simp [hg] at h
        | some e =>
          cases e with
          | field j' =>
            simp only [hg] at h
            obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat hwf.1 h hi y hy hn
            refine ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
            have hl := Rel.allowed_arity hcat hwf.1 hi z hz
            obtain ⟨d, rfl⟩ : ∃ d, j = z.length + d := ⟨j - z.length, by omega⟩
            rw [← hl, Nat.add_sub_cancel_left] at hg
            rw [getD_append_right']
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hg, Option.map_some,
              Option.getD_some, Expr.eval] at he ⊢
            exact he
          | _ => simp [hg] at h
  | .emit r m, hwf => fun h out ⟨i, hi, hout⟩ y hy hn => by
      subst hout
      rename_i j _ _ _
      simp only [cover] at h
      cases hm : m[j]? with
      | none => simp [hm] at h
      | some j' =>
        simp only [hm, Option.bind_some] at h
        obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat hwf.1 h hi y hy hn
        refine ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, hm] at he ⊢
        exact he
  | .aggregate r gs ms, hwf => fun h out ⟨i, hi, o, hp, hagg⟩ y hy hn => by
      rename_i j _ _ _
      simp only [cover] at h
      cases hg : gs[j]? with
      | none => simp [hg] at h
      | some e =>
        cases e with
        | field j' =>
          simp only [hg] at h
          obtain ⟨z, hz, he⟩ := cover_sound_allowed hcat hwf.1 h hi y hy hn
          have hne : gs.isEmpty = false := by
            cases gs with
            | nil => simp at hg
            | cons _ _ => rfl
          unfold aggAllowed at hagg
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hagg
          obtain ⟨ks, hks, hf⟩ := hagg
          obtain ⟨k, hk, hkc⟩ := hks.2.2 (groupKey gs z) (List.mem_map_of_mem hz)
          obtain ⟨row, hrow, vs, rfl, _⟩ := Forall2.mem_left hf hk
          have hj : j < (groupKey gs z).length := by
            simp only [groupKey, List.length_map]
            exact (List.getElem?_eq_some_iff.mp hg).1
          have hkl : j < k.length := by
            have := congrArg List.length hkc
            simp only [Row.canon, List.length_map] at this
            rw [this]; exact hj
          refine ⟨k ++ vs, hp.mem_iff.mpr hrow, ?_⟩
          rw [getD_append_left' hkl, getD_canonV_of_canon hkc j]
          simp only [groupKey, List.getD_eq_getElem?_getD, List.getElem?_map, hg,
            Option.map_some, Option.getD_some, Expr.eval]
          exact he
        | _ => simp [hg] at h
  | .values _ _, _ | .filter _ _, _ | .cross _ _, _ | .join _ _ _ _, _ | .fetch _ _ _, _
  | .unionAll _ _, _ | .window _ _ _ _, _ | .semi _ _ _ _, _
  | .unnest _ _, _ => fun h => by simp [cover] at h


theorem Rel.fkMatchS_sound_allowed {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact} (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {T : WindowKeys} (hT : T.SoundAllI Profile.reference.table cat)
    {R : ForeignKeys} (hR : R.Hold cat) {a b : Rel} {on : Expr}
    (hm : Rel.fkMatchS cat A F T R a b on = true) (ha : a.WF cat) (hb : b.WF cat)
    {x y : Relation} (hx : a.Allowed cat x) (hy : b.Allowed cat y) :
    ∀ row ∈ x, ∃ z ∈ y, (on.eval (row ++ z)).isTrue = true := by
  intro row hrow
  unfold Rel.fkMatchS at hm
  split at hm
  · rename_i i j hij
    split at hm
    · rename_i t c s p ho hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hm
      obtain ⟨hfk, hnn⟩ := hm
      have hmem := Rel.aeval_sound_allowedSz hcat hA hF hT (sz := false) ha nofun hx row hrow i
      have hxn : row.getD i .null ≠ .null := fun h0 => by
        rw [h0] at hmem
        simp only [AVal.Mem, AVal.MemR, List.getD_eq_getElem?_getD] at hmem hnn
        simp [hmem] at hnn
      obtain ⟨y0, hy0, hyx⟩ := Rel.originS_sound_allowed hcat ha ho hx row hrow hxn
      have hy0n : y0.getD c .null ≠ .null := Value.ne_null_of_canonV hyx hxn
      obtain ⟨w, hw, hwy⟩ := hR t _ hfk y0 hy0 hy0n
      obtain ⟨z, hz, hzw⟩ := Rel.cover_sound_allowed hcat hb hc hy w hw (by rw [hwy]; exact hy0n)
      refine ⟨z, hz, eqPair_sound hij (Rel.allowed_arity hcat ha hx row hrow) ?_ hxn⟩
      rw [hzw, hwy, hyx]
    · simp at hm
  · simp at hm


section
variable {cat : Catalog} {A : String → List AVal} {F : String → List Fact} {T : WindowKeys}
  {R : ForeignKeys}

/-- **Every result the written plan may give is one the rewritten plan may
give**, under foreign keys that hold. -/
theorem Rel.fkLeft_allowed (hcat : cat.WF) (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) (hT : T.SoundAllI Profile.reference.table cat)
    (hR : R.Hold cat) :
    ∀ {r : Rel}, r.WF cat → ∀ {out : Relation}, r.Allowed cat out →
      (r.fkLeft cat A F T R).Allowed cat out
  | .read _, _, _, h => h
  | .values _ _, _, _, h => h
  | .filter r _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .project r _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .emit r _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .cross a b, hwf, _, ⟨x, y, hx, hy, e⟩ =>
      ⟨x, y, fkLeft_allowed hcat hA hF hT hR hwf.1 hx,
        fkLeft_allowed hcat hA hF hT hR hwf.2 hy, e⟩
  | .join a b .inner _, hwf, _, ⟨x, y, hx, hy, e⟩ =>
      ⟨x, y, fkLeft_allowed hcat hA hF hT hR hwf.1 hx,
        fkLeft_allowed hcat hA hF hT hR hwf.2.1 hy, e⟩
  | .join a b .left on, hwf, _, ⟨x, y, hx, hy, e⟩ => by
      have hx' := fkLeft_allowed hcat hA hF hT hR hwf.1 hx
      have hy' := fkLeft_allowed hcat hA hF hT hR hwf.2.1 hy
      by_cases hm : Rel.fkMatchS cat A F T R a b on = true
      · simp only [fkLeft, hm, ↓reduceIte, Rel.Allowed]
        refine ⟨x, y, hx', hy', ?_⟩
        rw [← leftJoin_eq_inner (k := b.arity cat)
          (Rel.fkMatchS_sound_allowed hcat hA hF hT hR hm hwf.1 hwf.2.1 hx hy)]
        exact e
      · have hm' : Rel.fkMatchS cat A F T R a b on = false := by simpa using hm
        simp only [fkLeft, hm', Bool.false_eq_true, ↓reduceIte, Rel.Allowed]
        refine ⟨x, y, hx', hy', ?_⟩
        rw [arity_fkLeft]
        exact e
  | .fetch r _ _, hwf, _, ⟨i, hi, e⟩ =>
      ⟨i, fkLeft_allowed hcat hA hF hT hR (r := r) hwf hi, e⟩
  | .unionAll a b, hwf, _, ⟨x, y, hx, hy, e⟩ =>
      ⟨x, y, fkLeft_allowed hcat hA hF hT hR hwf.1 hx,
        fkLeft_allowed hcat hA hF hT hR hwf.2.1 hy, e⟩
  | .window r _ _ _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .semi a b _ _, hwf, _, ⟨x, y, hx, hy, e⟩ =>
      ⟨x, y, fkLeft_allowed hcat hA hF hT hR hwf.1 hx,
        fkLeft_allowed hcat hA hF hT hR hwf.2.1 hy, e⟩
  | .orderBy r _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .distinct r, hwf, _, ⟨i, hi, e⟩ =>
      ⟨i, fkLeft_allowed hcat hA hF hT hR (r := r) hwf hi, e⟩
  | .aggregate r _ _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩
  | .unnest r _, hwf, _, ⟨i, hi, e⟩ => ⟨i, fkLeft_allowed hcat hA hF hT hR hwf.1 hi, e⟩

end

/-- **The analysis with window keys proves a postcondition on every allowed
result**: `Rel.allowed_true` with a key oracle sound there. -/
theorem Rel.allowed_trueK {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {T : WindowKeys}
    (hT : T.SoundAllI Profile.reference.table cat) {L : String → Nat}
    (hL : ∀ t, L t ≤ (cat t).rows.length) {Q : Rel} (hQ : Q.WF cat)
    (hproved : (Q.aeval cat A F T false false L).all AVal.certainlyTrue = true) :
    ∀ {out : Relation}, Q.Allowed cat out → ∀ row ∈ out, ∀ v ∈ row, v = .bool true := by
  intro out hout row hrow v hv
  have hm := Rel.aeval_sound_allowedSzWith hcat hA hF hT hL (sz := false) hQ nofun hout row hrow
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hlen : j < (Q.aeval cat A F T false false L).length := by
    rw [Rel.aeval_length hQ, ← Rel.AllowedI.arity hcat hQ hout.toI row hrow]; exact hj
  have hc := List.all_eq_true.mp hproved _ (List.getElem_mem hlen)
  have := hm j
  simp only [List.getElem?_eq_getElem hlen, Option.getD_some, List.getD,
    List.getElem?_eq_getElem hj] at this
  exact AVal.certainlyTrue_mem hc this

/-- **Contract soundness for every allowed result, with window keys and the
foreign keys that hold**: `contract_sound_all_fk` over `Rel.Allowed`. -/
theorem contract_sound_allowed_fk {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {Q : Rel} (hQ : Q.WF cat)
    {T : WindowKeys} (hT : T.SoundAllI Profile.reference.table cat) {R : ForeignKeys}
    (hR : R.Hold cat) {L : String → Nat} (hL : ∀ t, L t ≤ (cat t).rows.length)
    (hproved : ((Q.fkLeft cat A F T R).aeval cat A F T false false L).all AVal.certainlyTrue = true) :
    ∀ {out : Relation}, Q.Allowed cat out → ∀ row ∈ out, ∀ v ∈ row, v = .bool true :=
  fun hout => Rel.allowed_trueK hcat hA hF hT hL (Rel.fkLeft_wf Q hQ) hproved
    (Rel.fkLeft_allowed hcat hA hF hT hR hQ hout)

end Substrait
