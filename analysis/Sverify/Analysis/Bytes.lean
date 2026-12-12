import Sverify.Analysis.Contracts.AllowedSound

/-!
# Data size: a proved byte bound per relation (#219, ruling 399)

A relation's data size is the bytes of its values, each cell rounded up to
its slot (`Value.cellSize`): what a columnar engine allocates for the cell,
with a string's or a list's payload on top. Each cell is sized by its
column's kind, so a NULL counts its kind's slot and no payload. The measure
is read by no part of `Rel.eval` or `Rel.Allowed`; the one trusted step from
it to memory is that an engine needs at most a constant factor over it
(#219, the 2026-11-02 decision).

`AVal.cellMax` bounds a cell from its column's kind and its abstract value:
a fixed-width kind by its slot, a string by the longest of the strings its
abstract value lists (`AVal.strs`), a list by its length bound and its
elements' bound. `AVal.rowMax` adds the cells of a row, and
`Relation.sizeAt_le` multiplies by a row bound. On a plan,
`Rel.bytes_le_allowed` bounds the data size of every result the reference
allows, rows whose expressions raise included: `Rel.aeval_sound_allowed`
carries no hypothesis on issues.
-/

namespace Substrait

mutual
/-- **The slot of a cell of kind `k`**, in bytes: what Arrow, DuckDB, Polars
and Spark allocate per cell, rounded up to the widest of them. A boolean 1
(Arrow packs bits, the engines' vectors a byte), a date 4 (32-bit days), the
integers, doubles, times and timestamps 8, a decimal 16 (128-bit), a string
or a list 16 (DuckDB's and Polars's 16-byte string view, Arrow's offsets,
Spark's 8-byte field and offset), a struct its fields' slots. A column whose
kind the plan doesn't say (`other`), or an opaque one, has none: 0 here, and
`AVal.cellMax` gives no bound for it. -/
def Kind.slot : Kind → Nat
  | .bool => 1
  | .date => 4
  | .int | .float | .time | .timeTz | .timeNs | .timeTzNs | .tod => 8
  | .dec _ _ | .str | .list _ => 16
  | .struct ks => Kind.slots ks
  | .other | .opaque => 0

/-- The slots of a struct's fields. -/
def Kind.slots : List Kind → Nat
  | [] => 0
  | k :: ks => Kind.slot k + Kind.slots ks
end

mutual
/-- **The data size of a cell** of kind `k` holding `v`: its slot, plus a
string's UTF-8 bytes or a list's elements. A value not of the kind (NULL
among them) counts the slot alone. -/
def Value.cellSize : Kind → Value → Nat
  | .str, .str s => Kind.slot .str + s.utf8ByteSize
  | .list k, .list vs => Kind.slot (.list k) + Value.cellsSize k vs
  | .struct ks, .struct vs => Value.fieldsSize ks vs
  | k, _ => k.slot
  termination_by k v => sizeOf k + sizeOf v

/-- The data size of a list's elements, each of kind `k`. -/
def Value.cellsSize (k : Kind) : List Value → Nat
  | [] => 0
  | v :: vs => Value.cellSize k v + Value.cellsSize k vs
  termination_by vs => sizeOf k + sizeOf vs

/-- The data size of a struct's fields: a missing field counts its slot. -/
def Value.fieldsSize : List Kind → List Value → Nat
  | [], _ => 0
  | ks, [] => Kind.slots ks
  | k :: ks, v :: vs => Value.cellSize k v + Value.fieldsSize ks vs
  termination_by ks vs => sizeOf ks + sizeOf vs
end

/-- The data size of a row whose columns have the kinds `ks`. -/
def Row.sizeAt : List Kind → Row → Nat
  | [], _ => 0
  | k :: ks, row => Value.cellSize k (row.headD .null) + Row.sizeAt ks row.tail

/-- **The data size of a relation** whose columns have the kinds `ks`. -/
def Relation.sizeAt (ks : List Kind) (rel : Relation) : Nat := (rel.map (Row.sizeAt ks)).sum

/-- **A bound on a cell's data size**, from its column's kind and abstract
value: a fixed-width kind's slot; a string's slot and the longest string `a`
lists; a list's slot and its length bound times its elements' bound. `none`
where `a` bounds no payload (any string, a list of unbounded length), and for
a struct, `other` and an opaque column. -/
def AVal.cellMax : Kind → AVal → Option Nat
  | .str, a =>
    if a.str then a.strs.map fun l => Kind.slot .str + (l.map String.utf8ByteSize).foldr max 0
    else some (Kind.slot .str)
  | .list k, a =>
    if a.list then
      match a.elems, a.card.hi with
      | some e, some h => (AVal.cellMax k e).map fun w => Kind.slot (.list k) + h.toNat * w
      | _, _ => none
    else some (Kind.slot (.list k))
  | .struct _, _ | .other, _ | .opaque, _ => none
  | k, _ => some k.slot

/-- A bound on the data size of a row whose columns have the kinds `ks` and
lie in `env`: the sum of the cells' bounds, `none` if a cell has none. -/
def AVal.rowMax : List Kind → List AVal → Option Nat
  | [], _ => some 0
  | k :: ks, env => (AVal.cellMax k (env.headD AVal.top)).bind fun w =>
      (AVal.rowMax ks env.tail).map (w + ·)

theorem le_foldr_max_utf8ByteSize {l : List String} {s : String} (h : s ∈ l) :
    s.utf8ByteSize ≤ (l.map String.utf8ByteSize).foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem Value.cellsSize_le {k : Kind} {w : Nat} :
    ∀ {vs : List Value}, (∀ v ∈ vs, Value.cellSize k v ≤ w) →
      Value.cellsSize k vs ≤ vs.length * w
  | [], _ => by simp [Value.cellsSize]
  | v :: vs, h => by
    simp only [Value.cellsSize, List.length_cons, Nat.succ_mul]
    have := h v (by simp)
    have := Value.cellsSize_le (vs := vs) fun x hx => h x (by simp [hx])
    omega

/-- **The cell bound is sound**: a value in `a` has at most `a.cellMax k`
bytes at kind `k`. -/
theorem AVal.cellMax_sound : ∀ {k : Kind} {a : AVal} {v : Value} {w : Nat},
    a.Mem v → a.cellMax k = some w → Value.cellSize k v ≤ w
  | .bool, _, v, _, _, h | .date, _, v, _, _, h | .int, _, v, _, _, h | .float, _, v, _, _, h
  | .time, _, v, _, _, h | .timeTz, _, v, _, _, h | .timeNs, _, v, _, _, h
  | .timeTzNs, _, v, _, _, h | .tod, _, v, _, _, h | .dec _ _, _, v, _, _, h => by
    simp only [AVal.cellMax, Option.some.injEq] at h; subst h; cases v <;> simp [Value.cellSize]
  | .str, a, v, w, hm, h => by
    simp only [AVal.cellMax] at h
    cases v with
    | str s =>
      simp only [AVal.Mem, AVal.MemR, Bool.and_eq_true, Option.all_eq_true] at hm
      obtain ⟨⟨hs, hl⟩, -⟩ := hm
      simp only [hs, ite_true, Option.map_eq_some_iff] at h
      obtain ⟨l, hl', rfl⟩ := h
      have := le_foldr_max_utf8ByteSize (List.contains_iff_mem.mp (hl l hl'))
      simp only [Value.cellSize, Kind.slot] at *; omega
    | _ =>
      split at h <;> first
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨l, _, rfl⟩ := h; simp [Value.cellSize])
        | (simp only [Option.some.injEq] at h; subst h; simp [Value.cellSize])
  | .list k, a, v, w, hm, h => by
    simp only [AVal.cellMax] at h
    cases v with
    | list vs =>
      simp only [AVal.Mem, AVal.MemR] at hm
      obtain ⟨hl, hc, he⟩ := hm
      simp only [hl, ite_true] at h
      split at h
      · rename_i e hi he' hh
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨we, hwe, rfl⟩ := h
        rw [he'] at he
        have hlen : vs.length ≤ hi.toNat := by
          have := hc.2 hi hh; omega
        have hcells := Value.cellsSize_le (k := k) (w := we) (vs := vs)
          fun x hx => AVal.cellMax_sound (AVal.memAll_iff.mp he x hx) hwe
        simp only [Value.cellSize, Kind.slot] at *
        have := Nat.mul_le_mul_right we hlen
        omega
      · simp at h
    | _ =>
      split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; simp [Value.cellSize]
        · simp at h
      · simp only [Option.some.injEq] at h; subst h; simp [Value.cellSize]
  | .struct _, _, _, _, _, h | .other, _, _, _, _, h | .opaque, _, _, _, _, h => by
    simp [AVal.cellMax] at h

theorem EnvMem.headD {env : List AVal} {row : Row} (h : EnvMem env row) :
    (env.headD AVal.top).Mem (row.headD .null) := by
  have := h 0
  cases env <;> cases row <;> simpa using this

theorem EnvMem.tail {env : List AVal} {row : Row} (h : EnvMem env row) :
    EnvMem env.tail row.tail := fun i => by
  have := h (i + 1)
  cases env <;> cases row <;> simpa using this

/-- **The row bound is sound.** -/
theorem AVal.rowMax_sound : ∀ {ks : List Kind} {env : List AVal} {row : Row} {w : Nat},
    EnvMem env row → AVal.rowMax ks env = some w → Row.sizeAt ks row ≤ w
  | [], _, _, _, _, h => by simp [AVal.rowMax] at h; simp [Row.sizeAt]
  | k :: ks, env, row, w, hm, h => by
    simp only [AVal.rowMax, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Row.sizeAt]
    have := AVal.cellMax_sound hm.headD ha
    have := AVal.rowMax_sound hm.tail hb
    omega

theorem Relation.sizeAt_le_length {ks : List Kind} {env : List AVal} {w : Nat}
    (hw : AVal.rowMax ks env = some w) :
    ∀ {out : Relation}, (∀ row ∈ out, EnvMem env row) → Relation.sizeAt ks out ≤ out.length * w
  | [], _ => by simp [Relation.sizeAt]
  | r :: rs, hm => by
    have h1 := AVal.rowMax_sound (hm r (by simp)) hw
    have h2 := Relation.sizeAt_le_length hw (out := rs) fun x hx => hm x (by simp [hx])
    simp only [Relation.sizeAt, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul] at h2 ⊢
    omega

/-- **Rows times the row bound** bounds a relation's data size. -/
theorem Relation.sizeAt_le {ks : List Kind} {env : List AVal} {w n : Nat}
    (hw : AVal.rowMax ks env = some w) {out : Relation} (hm : ∀ row ∈ out, EnvMem env row)
    (hn : out.length ≤ n) : Relation.sizeAt ks out ≤ n * w :=
  Nat.le_trans (Relation.sizeAt_le_length hw hm) (Nat.mul_le_mul_right w hn)

variable [Boxes.Ambient]

/-- **A plan's data size is bounded** (#219, ruling 399): on tables whose
rows lie in their abstract values and facts, every result the reference
allows for `r` with at most `n` rows has at most `n * w` bytes at the kinds
`ks`, where `w` bounds a row from `Rel.aeval`. It holds for rows whose
expressions raise as for the others: the abstract values carry no
hypothesis on issues. -/
theorem Rel.bytes_le_allowed {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row)
    {r : Rel} (hwf : r.WF cat) {out : Relation} (h : r.Allowed cat out)
    {ks : List Kind} {n w : Nat} (hn : out.length ≤ n)
    (hw : AVal.rowMax ks (r.aeval cat A F .none) = some w) :
    Relation.sizeAt ks out ≤ n * w :=
  Relation.sizeAt_le hw (Rel.aeval_sound_allowed hcat hA hF hwf h) hn

/-- `Rel.bytes_le_allowed` on every order (`Rel.OrderAllowed`), where the
row bounds of the capped plans are proved (`Rel.bytes_le_capped_all`). -/
theorem Rel.bytes_le_all {cat : Catalog} (hcat : cat.WF) {A : String → List AVal}
    {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row)
    {r : Rel} (hwf : r.WF cat) {out : Relation} (h : r.OrderAllowed cat out)
    {ks : List Kind} {n w : Nat} (hn : out.length ≤ n)
    (hw : AVal.rowMax ks (r.aeval cat A F .none) = some w) :
    Relation.sizeAt ks out ≤ n * w :=
  Relation.sizeAt_le hw (Rel.aeval_sound_all hcat hA hF (WindowKeys.none_soundAll cat) hwf h) hn

end Substrait
