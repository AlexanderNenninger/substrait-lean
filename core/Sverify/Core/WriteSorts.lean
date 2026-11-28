import Sverify.Core.Rel

/-!
# Sorts with their NULL placements written (#2539, ruling 289)

`Rel.writeSorts` writes every sort key's NULL placement as the reference reads
it (`SortKey.written`: `NULLS_LAST` where the key leaves it open, D8), and sorts
a clustered key in its direction, which clusters it. It acts on an `ORDER BY`'s
keys, a window's and each measure's. It is the shim every engine's
translation needs at its sorts (`Shim.null_order`, the `clustered` rows' "sort
on the keys"), stated once, on the plan: the checker writes every plan it hands
an engine through it.

* `Rel.eval_writeSorts`: the reference computes the same rows for it.
* `Rel.writeSorts_writeSorts`: it is idempotent, so a plan the checker wrote is
  written again unchanged.
* `Rel.sortsStatedB`: every key of the plan states its placement and none is
  clustered, which `writeSorts` makes true
  (`Rel.sortsStated_writeSorts`), and where it holds, `writeSorts` changes
  nothing (`Rel.writeSorts_of_sortsStated`).

`Rel.AllowedI.writeSorts` proves what an engine allows for the rewritten plan.
-/

namespace Substrait
variable [Boxes.Ambient]

/-! ## Keys -/

/-- A key with its NULL placement written as the reference reads it
(`firstNulls`), and in its direction where it was clustered. -/
def SortKey.written (k : SortKey) : SortKey :=
  { k with nullsFirst := k.firstNulls, nullsOpen := false, clustered := false }

omit [Boxes.Ambient] in
theorem SortKey.firstNulls_written (k : SortKey) : k.written.firstNulls = k.firstNulls := by
  simp [SortKey.written, SortKey.firstNulls]

omit [Boxes.Ambient] in
@[simp] theorem SortKey.col_written (k : SortKey) : k.written.col = k.col := rfl

omit [Boxes.Ambient] in
@[simp] theorem SortKey.desc_written (k : SortKey) : k.written.desc = k.desc := rfl

omit [Boxes.Ambient] in
theorem SortKey.le_written (k : SortKey) : k.written.le = k.le := by
  unfold SortKey.le SortKey.nullRank SortKey.valLe
  rw [SortKey.firstNulls_written]
  rfl

omit [Boxes.Ambient] in
theorem sortLe_written : ∀ ks : List SortKey, sortLe (ks.map SortKey.written) = sortLe ks
  | [] => rfl
  | k :: ks => by simp only [List.map_cons, sortLe, SortKey.le_written, sortLe_written ks]

omit [Boxes.Ambient] in
theorem SortKey.written_unclustered (ks : List SortKey) :
    (ks.map SortKey.written).all (!·.clustered) = true := by
  simp [SortKey.written]

/-! ## Plans -/

/-- A measure's sort with its keys written. -/
def Measure.writeSorts (m : Measure) : Measure := { m with sort := m.sort.map SortKey.written }

/-- A window function's measure with its sort written. -/
def WinFn.writeSorts : WinFn → WinFn
  | .agg m sort fr => .agg m.writeSorts sort fr
  | f => f

/-- **Every sort of the plan with its keys written**: an `ORDER BY`'s, a
window's and each measure's. -/
def Rel.writeSorts : Rel → Rel
  | .read t => .read t
  | .values n rows => .values n rows
  | .filter r c => .filter r.writeSorts c
  | .project r es => .project r.writeSorts es
  | .emit r m => .emit r.writeSorts m
  | .cross a b => .cross a.writeSorts b.writeSorts
  | .join a b ty on => .join a.writeSorts b.writeSorts ty on
  | .fetch r o c => .fetch r.writeSorts o c
  | .unionAll a b => .unionAll a.writeSorts b.writeSorts
  | .window r part sort fns => .window r.writeSorts part (sort.map SortKey.written) (fns.map WinFn.writeSorts)
  | .semi a b anti on => .semi a.writeSorts b.writeSorts anti on
  | .orderBy r keys => .orderBy r.writeSorts (keys.map SortKey.written)
  | .distinct r => .distinct r.writeSorts
  | .aggregate r gs ms => .aggregate r.writeSorts gs (ms.map Measure.writeSorts)
  | .unnest r c => .unnest r.writeSorts c

omit [Boxes.Ambient] in
theorem Rel.arity_writeSorts (cat : Catalog) : ∀ r : Rel, r.writeSorts.arity cat = r.arity cat
  | .read _ | .values _ _ => rfl
  | .filter r _ | .fetch r _ _ | .orderBy r _ | .distinct r | .unnest r _ =>
    Rel.arity_writeSorts cat r
  | .project r _ | .window r _ _ _ => by
    simp only [Rel.writeSorts, Rel.arity, Rel.arity_writeSorts cat r, List.length_map]
  | .emit _ _ => rfl
  | .cross a b | .join a b _ _ => by
    simp only [Rel.writeSorts, Rel.arity, Rel.arity_writeSorts cat a, Rel.arity_writeSorts cat b]
  | .unionAll a _ | .semi a _ _ _ => Rel.arity_writeSorts cat a
  | .aggregate _ _ _ => by simp only [Rel.writeSorts, Rel.arity, List.length_map]

omit [Boxes.Ambient] in
@[simp] theorem Measure.fn_writeSorts (m : Measure) : m.writeSorts.fn = m.fn := rfl

omit [Boxes.Ambient] in
@[simp] theorem Measure.sort_writeSorts (m : Measure) :
    m.writeSorts.sort = m.sort.map SortKey.written := rfl

theorem Measure.inputs_writeSorts (m : Measure) (rows : Relation) (I : Impl) :
    m.writeSorts.inputs rows I = m.inputs rows I := rfl

theorem Measure.eval_writeSorts (m : Measure) (rows : Relation) (I : Impl) :
    Measure.eval rows m.writeSorts I = Measure.eval rows m I := by
  simp only [Measure.eval, Measure.fn_writeSorts, Measure.sort_writeSorts, sortLe_written,
    Measure.inputs_writeSorts]

theorem WinFn.valueIn_writeSorts (f : WinFn) (pb : List Row) (x : Row) (pa : List Row) :
    f.writeSorts.valueIn pb x pa = f.valueIn pb x pa := by
  cases f <;> simp only [WinFn.writeSorts, WinFn.valueIn]
  exact Measure.eval_writeSorts _ _ _

theorem windowRows_writeSorts (part : List Nat) (fns : List WinFn) :
    ∀ before after : List Row,
      windowRows part (fns.map WinFn.writeSorts) before after = windowRows part fns before after
  | _, [] => rfl
  | before, x :: after => by
    simp only [windowRows, List.map_map, windowRows_writeSorts part fns (before ++ [x]) after]
    congr 2
    exact List.map_congr_left fun f _ => WinFn.valueIn_writeSorts f _ _ _

theorem aggregateEval_writeSorts (gs : List Expr) (ms : List Measure) (rows : Relation)
    (I : Impl) : aggregateEval gs (ms.map Measure.writeSorts) rows I = aggregateEval gs ms rows I := by
  simp only [aggregateEval, List.map_map, Function.comp_def, Measure.eval_writeSorts]

/-- **The reference computes the same rows for the rewritten plan**: the plan
the checker writes for an engine is the plan it proved. -/
theorem Rel.eval_writeSorts (cat : Catalog) (I : Impl) :
    ∀ r : Rel, r.writeSorts.eval cat I = r.eval cat I
  | .read _ | .values _ _ => rfl
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .distinct r | .unnest r _ => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I r]
  | .cross a b | .unionAll a b | .semi a b _ _ | .join a b .inner _ => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I a, Rel.eval_writeSorts cat I b]
  | .join a b .left _ => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I a, Rel.eval_writeSorts cat I b,
      Rel.arity_writeSorts]
  | .window r part sort fns => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I r, windowEval, sortLe_written,
      windowRows_writeSorts]
  | .orderBy r keys => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I r, sortLe_written]
  | .aggregate r gs ms => by
    simp only [Rel.writeSorts, Rel.eval, Rel.eval_writeSorts cat I r, aggregateEval_writeSorts]

/-! ## Stated sorts, and idempotence -/

/-- The key states its placement and is not clustered. -/
def SortKey.stated (k : SortKey) : Bool := !k.nullsOpen && !k.clustered

/-- Every key of the measure's sort is stated. -/
def Measure.sortsStated (m : Measure) : Bool := m.sort.all SortKey.stated

/-- A window function's measure's sort is stated. -/
def WinFn.sortsStated : WinFn → Bool
  | .agg m _ _ => m.sortsStated
  | _ => true

/-- **Every sort key of the plan states its placement and none is clustered**
(ruling 289 O2): an `ORDER BY`'s, a window's and each measure's. -/
def Rel.sortsStatedB : Rel → Bool
  | .read _ | .values _ _ => true
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .distinct r | .unnest r _ =>
    r.sortsStatedB
  | .cross a b | .unionAll a b | .join a b _ _ | .semi a b _ _ => a.sortsStatedB && b.sortsStatedB
  | .window r _ sort fns => r.sortsStatedB && sort.all SortKey.stated && fns.all WinFn.sortsStated
  | .orderBy r keys => r.sortsStatedB && keys.all SortKey.stated
  | .aggregate r _ ms => r.sortsStatedB && ms.all Measure.sortsStated

omit [Boxes.Ambient] in
theorem SortKey.written_of_stated {k : SortKey} (h : k.stated = true) : k.written = k := by
  obtain ⟨col, desc, nf, no, cl⟩ := k
  simp only [SortKey.stated, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [SortKey.written, SortKey.firstNulls]

omit [Boxes.Ambient] in
theorem SortKey.stated_written (k : SortKey) : k.written.stated = true := by
  simp [SortKey.written, SortKey.stated]

omit [Boxes.Ambient] in
theorem map_written_of_stated {ks : List SortKey} (h : ks.all SortKey.stated = true) :
    ks.map SortKey.written = ks := by
  rw [List.all_eq_true] at h
  exact (List.map_congr_left fun k hk => SortKey.written_of_stated (h k hk)).trans (List.map_id _)

omit [Boxes.Ambient] in
theorem all_stated_written (ks : List SortKey) : (ks.map SortKey.written).all SortKey.stated = true := by
  simp [SortKey.stated_written]

omit [Boxes.Ambient] in
theorem Measure.writeSorts_of_stated {m : Measure} (h : m.sortsStated = true) : m.writeSorts = m := by
  simp only [Measure.writeSorts, map_written_of_stated h]

omit [Boxes.Ambient] in
theorem WinFn.writeSorts_of_stated {f : WinFn} (h : f.sortsStated = true) : f.writeSorts = f := by
  cases f <;> simp_all [WinFn.writeSorts, WinFn.sortsStated, Measure.writeSorts_of_stated]

omit [Boxes.Ambient] in
/-- **Where every key is stated, `writeSorts` changes nothing.** -/
theorem Rel.writeSorts_of_sortsStated : ∀ {r : Rel}, r.sortsStatedB = true → r.writeSorts = r
  | .read _, _ | .values _ _, _ => rfl
  | .filter r _, h | .project r _, h | .emit r _, h | .fetch r _ _, h | .distinct r, h
  | .unnest r _, h => by simp only [Rel.writeSorts, Rel.writeSorts_of_sortsStated (r := r) h]
  | .cross a b, h | .unionAll a b, h | .join a b _ _, h | .semi a b _ _, h => by
    simp only [Rel.sortsStatedB, Bool.and_eq_true] at h
    simp only [Rel.writeSorts, Rel.writeSorts_of_sortsStated h.1, Rel.writeSorts_of_sortsStated h.2]
  | .window r _ sort fns, h => by
    simp only [Rel.sortsStatedB, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Rel.writeSorts, Rel.writeSorts_of_sortsStated h.1.1,
      map_written_of_stated (List.all_eq_true.mpr h.1.2),
      (List.map_congr_left fun f hf => WinFn.writeSorts_of_stated (h.2 f hf)).trans (List.map_id _)]
  | .orderBy r keys, h => by
    simp only [Rel.sortsStatedB, Bool.and_eq_true] at h
    simp only [Rel.writeSorts, Rel.writeSorts_of_sortsStated h.1, map_written_of_stated h.2]
  | .aggregate r _ ms, h => by
    simp only [Rel.sortsStatedB, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Rel.writeSorts, Rel.writeSorts_of_sortsStated h.1,
      (List.map_congr_left fun m hm => Measure.writeSorts_of_stated (h.2 m hm)).trans (List.map_id _)]

omit [Boxes.Ambient] in
/-- **`writeSorts` states every key.** -/
theorem Rel.sortsStated_writeSorts : ∀ r : Rel, r.writeSorts.sortsStatedB = true
  | .read _ | .values _ _ => rfl
  | .filter r _ | .project r _ | .emit r _ | .fetch r _ _ | .distinct r | .unnest r _ =>
    Rel.sortsStated_writeSorts r
  | .cross a b | .unionAll a b | .join a b _ _ | .semi a b _ _ => by
    simp only [Rel.writeSorts, Rel.sortsStatedB, Rel.sortsStated_writeSorts a,
      Rel.sortsStated_writeSorts b, Bool.and_self]
  | .window r _ sort fns => by
    simp only [Rel.writeSorts, Rel.sortsStatedB, Rel.sortsStated_writeSorts r, all_stated_written,
      Bool.true_and]
    rw [List.all_eq_true]
    intro f hf
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf
    cases g <;> simp [WinFn.writeSorts, WinFn.sortsStated, Measure.sortsStated, Measure.writeSorts,
      SortKey.stated_written]
  | .orderBy r keys => by
    simp only [Rel.writeSorts, Rel.sortsStatedB, Rel.sortsStated_writeSorts r, all_stated_written,
      Bool.and_self]
  | .aggregate r _ ms => by
    simp only [Rel.writeSorts, Rel.sortsStatedB, Rel.sortsStated_writeSorts r, Bool.true_and,
      List.all_map, List.all_eq_true, Function.comp_apply]
    intro m _
    simp [Measure.sortsStated, Measure.writeSorts, SortKey.stated_written]

omit [Boxes.Ambient] in
/-- **`writeSorts` is idempotent** (ruling 289 O3): a plan the checker wrote is
written again unchanged. -/
theorem Rel.writeSorts_writeSorts (r : Rel) : r.writeSorts.writeSorts = r.writeSorts :=
  Rel.writeSorts_of_sortsStated (Rel.sortsStated_writeSorts r)

end Substrait
