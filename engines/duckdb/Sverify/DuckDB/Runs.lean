import Sverify.DuckDB.Engine
import Sverify.Engines.LoweredRuns

/-!
# DuckDB's run, both branches (#2539 C3, D77, rulings 342 and 343)

Branch (i): DuckDB (default settings) runs the plan the checker writes for its table,
lowered by `Lowering.duckdb`; where the plan clause holds and the lowered expressions
reach only Lean-exact entries (here the native ones), its result is one DuckDB's
approximate table allows (`Engine.duckdb_soundRuns`). Branch (ii) is `Engine.duckdb_sound`
under `NoRaiseSide`, unchanged (ruling 342 Q3). The two are joined by `Engine.sound_join`.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- DuckDB's table entries proved Lean-exact: the native ones. -/
abbrev Lowering.duckdbFlags : Lowering.duckdb.LeanFlags := Lowering.LeanFlags.native _

theorem Lowering.duckdb_blindNative : Lowering.duckdb.BlindNative :=
  ⟨fun u hu => by cases u <;> simp [Functions.Ctor.valueBlind] at hu <;> rfl,
    fun b hb => by cases b <;> simp [Functions.Ctor.valueBlind] at hb <;> rfl⟩

/-- DuckDB's lowering is total, so its `lower` is `lowerRel?`'s. -/
theorem Engine.duckdb_lower_eq (r : Rel) :
    (Engine.duckdb {} rfl).lower r = (Lowering.duckdb.lowerRel? r).toOption := by
  rw [Lowering.lowerRel?_total Lowering.duckdb_total]; rfl

/-- **Branch (i) for DuckDB** (D77). -/
theorem Engine.duckdb_soundRuns :
    (Engine.duckdb {} rfl).SoundRuns
      (Engine.LoweredSide (Engine.duckdb {} rfl) Lowering.duckdb Lowering.duckdbFlags) :=
  Engine.soundRuns_of_table
    (ProfileTable.honoursNulls_of_honoursNullsB rfl)
    (fun b hb => by
      have h : (Engine.duckdb {} rfl).table.allows "agg.quant" "quantile_interp" [] = ["LINEAR"] := rfl
      rw [h, List.mem_singleton] at hb
      simp [hb])
    rfl Lowering.duckdb_blindNative _ fun _ _ _ => Engine.duckdb_lower_eq _

/-- **DuckDB's run, on the branch the checker decides** (ruling 343 J1). -/
theorem Engine.duckdb_sound_join {cat : Catalog} {r : Rel} (d : Bool)
    (hs : Engine.BranchSide
      (Engine.LoweredSide (Engine.duckdb {} rfl) Lowering.duckdb Lowering.duckdbFlags)
      (Engine.duckdb {} rfl).NoRaiseSide cat r d) : (Engine.duckdb {} rfl).BranchClaim cat r d :=
  Engine.sound_join Engine.duckdb_soundRuns Engine.duckdb_sound d hs

end Substrait
