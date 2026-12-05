import Sverify.Polars.Engine
import Sverify.Engines.LoweredRuns

/-!
# Polars's run, both branches (#2539 C3, D77, rulings 342 and 343)

Branch (i): Polars runs the plan the checker writes for its table, lowered by
`Lowering.polars`; where the plan clause holds and the lowered expressions reach only
Lean-exact entries (here the native ones), its result is one Polars's approximate table
allows (`Engine.polars_soundRuns`). Branch (ii) is `Engine.polars_sound`, unchanged. The
two are joined by `Engine.sound_join` (`Engine.polars_sound_join`).
-/

namespace Substrait

variable [Boxes.Ambient]

/-- Polars's table entries proved Lean-exact: the native ones. -/
abbrev Lowering.polarsFlags : Lowering.polars.LeanFlags := Lowering.LeanFlags.native _

theorem Lowering.polars_blindNative : Lowering.polars.BlindNative :=
  ⟨fun u hu => by cases u <;> simp [Functions.Ctor.valueBlind] at hu <;> rfl,
    fun b hb => by cases b <;> simp [Functions.Ctor.valueBlind] at hb <;> rfl⟩

/-- **Branch (i) for Polars** (D77). -/
theorem Engine.polars_soundRuns :
    Engine.polars.SoundRuns (Engine.LoweredSide Engine.polars Lowering.polars Lowering.polarsFlags) :=
  Engine.soundRuns_of_table
    (ProfileTable.honoursNulls_of_honoursNullsB rfl)
    (fun b hb => by
      have h : Engine.polars.table.allows "agg.quant" "quantile_interp" [] = ["LINEAR_DIFF"] := rfl
      rw [h, List.mem_singleton] at hb
      simp [hb])
    rfl Lowering.polars_blindNative _ fun _ _ _ => rfl

/-- **Polars's run, on the branch the checker decides** (ruling 343 J1). -/
theorem Engine.polars_sound_join {cat : Catalog} {r : Rel} (d : Bool)
    (hs : Engine.BranchSide (Engine.LoweredSide Engine.polars Lowering.polars Lowering.polarsFlags)
      Engine.PolarsSide cat r d) : Engine.polars.BranchClaim cat r d :=
  Engine.sound_join Engine.polars_soundRuns Engine.polars_sound d hs

end Substrait
