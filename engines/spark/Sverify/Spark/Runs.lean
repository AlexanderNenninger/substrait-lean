import Sverify.Spark.Engine
import Sverify.Engines.LoweredRuns

/-!
# Spark's run, both branches (#2539 C3, D77, rulings 342, 343 and 358)

Branch (i): Spark runs the plan the checker writes for its table, lowered by
`Lowering.spark`; where the plan clause holds and the lowered expressions reach only
Lean-exact entries (here the native ones), its result is one Spark's approximate table
allows (`Engine.spark_soundRuns`). Branch (ii) is `Engine.spark_sound` under `SparkSide`,
unchanged. The two are joined by `Engine.sound_join`.

The writer renders an ordered `first`, `last` and `array_agg` with a sort no theorem
covers; D77 excepts the renderings `docs/trusted-base.md` names (#2824).
-/

namespace Substrait

variable [Boxes.Ambient]

/-- Spark's table entries proved Lean-exact: the native ones. -/
abbrev Lowering.sparkFlags : Lowering.spark.LeanFlags := Lowering.LeanFlags.native _

theorem Lowering.spark_blindNative : Lowering.spark.BlindNative :=
  ⟨fun u hu => by cases u <;> simp [Functions.Ctor.valueBlind] at hu <;> rfl,
    fun b hb => by cases b <;> simp [Functions.Ctor.valueBlind] at hb <;> rfl⟩

/-- **Branch (i) for Spark** (D77). -/
theorem Engine.spark_soundRuns :
    Engine.spark.SoundRuns (Engine.LoweredSide Engine.spark Lowering.spark Lowering.sparkFlags) :=
  Engine.soundRuns_of_table
    (ProfileTable.honoursNulls_of_honoursNullsB rfl)
    (fun b hb => by
      have h : Engine.spark.table.allows "agg.quant" "quantile_interp" [] = ["LINEAR_DIFF"] := rfl
      rw [h, List.mem_singleton] at hb
      simp [hb])
    rfl Lowering.spark_blindNative _ fun _ _ _ => rfl

/-- **Spark's run, on the branch the checker decides** (ruling 343 J1). -/
theorem Engine.spark_sound_join {cat : Catalog} {r : Rel} (d : Bool)
    (hs : Engine.BranchSide (Engine.LoweredSide Engine.spark Lowering.spark Lowering.sparkFlags)
      Engine.SparkSide cat r d) : Engine.spark.BranchClaim cat r d :=
  Engine.sound_join Engine.spark_soundRuns Engine.spark_sound d hs

end Substrait
