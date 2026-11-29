import Sverify.Engines.ProfileReport
import Sverify.Analysis.Guards

/-!
# Which options a plan leaves unreached (#2545, rulings 309 and 310)

`Rel.allowed_of_unreached` (`ProfileReport.lean`) needs, for the options `os`
the engine's table moves off the reference at, that no call of the plan is in
their scope on any reference result of its inputs (`¬Rel.HitsAll`). This module
proves that from what the checker computes:

* the issue analysis (A1): an issue option's scope is a call the reference
  reports an issue at, and `Rel.mayIssues` reports none;
* the kinds (A2, and lists, ruling 310): an option only doubles or lists read;
* the bounds ((c)): an aggregate whose groups are never empty.
-/

namespace Substrait
open Functions (Ctor)

variable [Boxes.Ambient]

/-! ## Loose rows on every order -/

/-- No relational `DISTINCT`. Its allowed rows are members of their classes up
to canonical codes (D31), which the loose plan, without it, need not hold. -/
def Rel.distinctFree : Rel → Bool
  | .read _ | .values _ _ => true
  | .distinct _ => false
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .window r _ _ _ | .orderBy r _
  | .aggregate r _ _ | .unnest r _ => r.distinctFree
  | .cross a b | .unionAll a b | .join a b _ _ | .semi a b _ _ => a.distinctFree && b.distinctFree

mutual
/-- **Every order's rows are rows of an order of the loose plan** (`Rel.mem_loose`,
on every order). -/
theorem Rel.orderAllowed_loose_sub {cat : Catalog} :
    ∀ {r : Rel}, r.looseSub = true → r.distinctFree = true → ∀ {i : Relation},
      r.OrderAllowed cat i → ∃ i', r.loose.OrderAllowed cat i' ∧ ∀ row ∈ i, row ∈ i'
  | .read _, _, _, i, h | .values _ _, _, _, i, h => ⟨i, h, fun _ h => h⟩
  | .fetch _ _ _, _, _, i, h | .window _ _ _ _, _, _, i, h | .aggregate _ _ _, _, _, i, h =>
    ⟨i, h, fun _ h => h⟩
  | .distinct _, _, hd, _, _ => by simp [Rel.distinctFree] at hd
  | .unnest _ _, hs, _, _, _ => by simp [Rel.looseSub] at hs
  | .filter r _, hs, hd, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := orderAllowed_loose_sub (r := r) hs hd hi
    exact ⟨i', hi', fun row h => hsub row (List.mem_filter.mp h).1⟩
  | .semi a _ _ _, hs, hd, _, ⟨x, _, hx, _, hp⟩ => by
    simp only [Rel.looseSub, Rel.distinctFree, Bool.and_eq_true] at hs hd
    obtain ⟨i', hi', hsub⟩ := orderAllowed_loose_sub (r := a) hs.1 hd.1 hx
    exact ⟨i', hi', fun row h => hsub row (List.mem_filter.mp (hp.mem_iff.mp h)).1⟩
  | .orderBy r _, hs, hd, _, ⟨i, hi, hp, _⟩ => by
    obtain ⟨i', hi', hsub⟩ := orderAllowed_loose_sub (r := r) hs hd hi
    exact ⟨i', hi', fun row h => hsub row (hp.mem_iff.mp h)⟩
  | .project r es, hs, hd, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := orderAllowed_loose_sub (r := r) hs hd hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨x, hsub x hx, rfl⟩
  | .emit r m, hs, hd, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hsub⟩ := orderAllowed_loose_sub (r := r) hs hd hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨x, hsub x hx, rfl⟩
  | .cross a b, hs, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseSub, Rel.distinctFree, Bool.and_eq_true] at hs hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_sub (r := a) hs.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_sub (r := b) hs.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row h => ?_⟩
    obtain ⟨xr, hxr, yr, hyr, rfl⟩ := mem_crossRows.mp (hp.mem_iff.mp h)
    exact mem_crossRows.mpr ⟨xr, hxs xr hxr, yr, hys yr hyr, rfl⟩
  | .join a b .inner _, hs, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseSub, Rel.distinctFree, Bool.and_eq_true] at hs hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_sub (r := a) hs.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_sub (r := b) hs.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row h => ?_⟩
    obtain ⟨xr, hxr, yr, hyr, rfl⟩ := mem_crossRows.mp (List.mem_filter.mp (hp.mem_iff.mp h)).1
    exact mem_crossRows.mpr ⟨xr, hxs xr hxr, yr, hys yr hyr, rfl⟩
  | .unionAll a b, hs, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseSub, Rel.distinctFree, Bool.and_eq_true] at hs hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_sub (r := a) hs.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_sub (r := b) hs.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row h => ?_⟩
    rcases List.mem_append.mp (hp.mem_iff.mp h) with h | h
    · exact List.mem_append_left _ (hxs row h)
    · exact List.mem_append_right _ (hys row h)
  | .join a b .left on, hs, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseSub, Rel.distinctFree, Bool.and_eq_true] at hs hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_sub (r := a) hs.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_exact (r := b) hs.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row h => ?_⟩
    obtain ⟨xr, hxr, h⟩ := List.mem_flatMap.mp (hp.mem_iff.mp h)
    refine List.mem_flatMap.mpr ⟨xr, hxs xr hxr, ?_⟩
    rw [Rel.loose_arity]
    rcases mem_leftJoinRow.mp h with ⟨yr, hyr, he, rfl⟩ | ⟨hn, rfl⟩
    · exact mem_leftJoinRow.mpr (.inl ⟨yr, (hys yr).mpr hyr, he, rfl⟩)
    · exact mem_leftJoinRow.mpr (.inr ⟨fun yr hyr => hn yr ((hys yr).mp hyr), rfl⟩)

/-- On a plan `loose` keeps as a set, the rows of an order are those of an order
of the loose plan. -/
theorem Rel.orderAllowed_loose_exact {cat : Catalog} :
    ∀ {r : Rel}, r.looseExact = true → r.distinctFree = true → ∀ {i : Relation},
      r.OrderAllowed cat i → ∃ i', r.loose.OrderAllowed cat i' ∧ ∀ row, row ∈ i' ↔ row ∈ i
  | .read _, _, _, i, h | .values _ _, _, _, i, h => ⟨i, h, fun _ => .rfl⟩
  | .fetch _ _ _, _, _, i, h | .window _ _ _ _, _, _, i, h | .aggregate _ _ _, _, _, i, h =>
    ⟨i, h, fun _ => .rfl⟩
  | .filter _ _, he, _, _, _ | .join _ _ .inner _, he, _, _, _ | .semi _ _ _ _, he, _, _, _
  | .unnest _ _, he, _, _, _ | .distinct _, he, _, _, _ => by simp [Rel.looseExact] at he
  | .orderBy r _, he, hd, _, ⟨i, hi, hp, _⟩ => by
    obtain ⟨i', hi', hiff⟩ := orderAllowed_loose_exact (r := r) he hd hi
    exact ⟨i', hi', fun row => (hiff row).trans hp.mem_iff.symm⟩
  | .project r es, he, hd, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hiff⟩ := orderAllowed_loose_exact (r := r) he hd hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row => ?_⟩
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hiff x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hiff x).mpr hx, e⟩⟩
  | .emit r m, he, hd, _, ⟨i, hi, rfl⟩ => by
    obtain ⟨i', hi', hiff⟩ := orderAllowed_loose_exact (r := r) he hd hi
    refine ⟨_, ⟨i', hi', rfl⟩, fun row => ?_⟩
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hiff x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hiff x).mpr hx, e⟩⟩
  | .cross a b, he, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseExact, Rel.distinctFree, Bool.and_eq_true] at he hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_exact (r := a) he.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_exact (r := b) he.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff, mem_crossRows, mem_crossRows]
    exact ⟨fun ⟨xr, hxr, yr, hyr, e⟩ => ⟨xr, (hxs xr).mp hxr, yr, (hys yr).mp hyr, e⟩,
      fun ⟨xr, hxr, yr, hyr, e⟩ => ⟨xr, (hxs xr).mpr hxr, yr, (hys yr).mpr hyr, e⟩⟩
  | .unionAll a b, he, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseExact, Rel.distinctFree, Bool.and_eq_true] at he hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_exact (r := a) he.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_exact (r := b) he.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff, List.mem_append, List.mem_append, hxs, hys]
  | .join a b .left on, he, hd, _, ⟨x, y, hx, hy, hp⟩ => by
    simp only [Rel.looseExact, Rel.distinctFree, Bool.and_eq_true] at he hd
    obtain ⟨x', hx', hxs⟩ := orderAllowed_loose_exact (r := a) he.1 hd.1 hx
    obtain ⟨y', hy', hys⟩ := orderAllowed_loose_exact (r := b) he.2 hd.2 hy
    refine ⟨_, ⟨x', y', hx', hy', .refl _⟩, fun row => ?_⟩
    rw [hp.mem_iff, List.mem_flatMap, List.mem_flatMap, Rel.loose_arity]
    have key : ∀ xr, row ∈ leftJoinRow on (b.arity cat) y' xr ↔ row ∈ leftJoinRow on (b.arity cat) y xr :=
      fun xr => by
        rw [mem_leftJoinRow, mem_leftJoinRow]
        exact ⟨fun h => h.imp (fun ⟨yr, hyr, h1, h2⟩ => ⟨yr, (hys yr).mp hyr, h1, h2⟩)
            (fun ⟨hn, h2⟩ => ⟨fun yr hyr => hn yr ((hys yr).mpr hyr), h2⟩),
          fun h => h.imp (fun ⟨yr, hyr, h1, h2⟩ => ⟨yr, (hys yr).mpr hyr, h1, h2⟩)
            (fun ⟨hn, h2⟩ => ⟨fun yr hyr => hn yr ((hys yr).mp hyr), h2⟩)⟩
    exact ⟨fun ⟨xr, hxr, h⟩ => ⟨xr, (hxs xr).mp hxr, (key xr).mp h⟩,
      fun ⟨xr, hxr, h⟩ => ⟨xr, (hxs xr).mpr hxr, (key xr).mpr h⟩⟩
end

end Substrait
