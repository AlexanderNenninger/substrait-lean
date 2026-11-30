import Sverify.Engines.LeanExact
import Sverify.Engines.WrittenPlan

/-!
# What an engine runs, and branch (i) of its soundness (#2539 C3, D77, ruling 342)

D77: an engine runs the plan the checker writes for its table (`Rel.enginePlan`), lowered
by `E.lower` (ruling 342 Q2: `E.lower` stays catalog-free; the composition is stated here
once). `Engine.RunsWritten` is the trusted claim about that run: its result is one `E`'s
table allows for the lowered written plan, with `E`'s own functions.

Branch (i) (ruling 342 B2): for an engine whose lowering is a table `L`
(`E.lower r = (L.lowerRel? r).toOption`), where the plan clause `Engine.LoweredPlan`
holds and the plan reaches only Lean-exact entries (`Rel.leanB`), such a result is one the
engine's approximate table allows for the plan (`Engine.runsWritten_approx`).
-/

namespace Substrait

variable [Boxes.Ambient]

/-- **D77's trusted claim**: what `E` returns for `r` on `cat` is `out`, a result `E`'s
table allows, with `E`'s functions, for the plan `E` runs: the plan the checker writes for
`E`'s table (`Rel.enginePlan`), lowered by `E.lower`. -/
def Engine.RunsWritten (E : Engine) (cat : Catalog) (r : Rel) (out : Relation) : Prop :=
  ∃ r', E.lower (r.enginePlan E.table cat) = some r' ∧ r'.AllowedI E.table E.impl cat out

/-- A table with a native `=` lowers the empty kind's guard to itself. -/
theorem Lowering.lower_emptyGuard {p : Profile} {L : Lowering p} (heq : L.nativeBin .eq = true)
    (v n : Nat) : L.lower (emptyGuard v n) = some (emptyGuard v n) := by
  simp only [Lowering.nativeBin, Option.any_eq_true, beq_iff_eq] at heq
  obtain ⟨e, he, ht⟩ := heq
  simp [emptyGuard, Lowering.lower, Lowering.lowerWith, he, ht, Expr.keepGuards, Expr.subst]

/-- **Branch (i) of an engine's soundness** (D77, ruling 342 B2): for an engine whose
lowering is the table `L`, a result it runs for `r` (`Engine.RunsWritten`) is one its
approximate table allows for `r` with Lean's functions, where
* `E`'s table keeps a key's stated placement and interpolates quantiles as modelled
  (decided of the table);
* `L`'s `=` is native, so it keeps the shims' guards (ruling 338 P1);
* the plan clause `Engine.LoweredPlan` holds (decided per plan, ruling 340 W1);
* the plan's lowered expressions reach only Lean-exact entries (`Rel.leanB`, ruling 342 B1);
* the catalog meets the preconditions and `r` the size hypothesis (the data part). -/
theorem Engine.runsWritten_approx {E : Engine} {p : Profile} {L : Lowering p}
    (hE : ∀ r, E.lower r = (L.lowerRel? r).toOption) (hn : E.table.HonoursNulls)
    (hq : ∀ b ∈ E.table.allows "agg.quant" "quantile_interp" [],
      b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF")
    (heq : L.nativeBin .eq = true) (Fl : L.LeanFlags)
    {cat : Catalog} (hcat : cat.WF) {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI E.table.approx cat) {tk : String → List Kind} (hk : cat.HasKinds tk)
    {r : Rel} (hsm : r.SmallAllI E.table.approx cat)
    (hp : Engine.LoweredPlan E.table cat A F T tk L.lowerE r) (hl : r.leanB Fl = true)
    {out : Relation} (h : E.RunsWritten cat r out) :
    r.AllowedI E.table.approx Impl.lean cat out := by
  obtain ⟨r', hr', ho⟩ := h
  rw [hE] at hr'
  have hr'' : r' = (r.enginePlan E.table cat).mapExprs L.lowerE := by
    simp only [Lowering.lowerRel?] at hr'
    split at hr' <;> simp_all [Except.toOption]
  subst hr''
  have hg : ∀ k ∈ aggShimKinds, ∀ v h, L.lowerE (k.guard v h) = k.guard v h := by
    intro k hk v h
    simp only [aggShimKinds, List.mem_singleton] at hk
    subst hk
    simp only [Lowering.lowerE, AggShimKind.empty, Lowering.lower_emptyGuard heq, Option.getD_some]
  exact Rel.AllowedP.lowered hn hq hcat hA hF hT hk (fun _ => rfl) hg hsm hp
    (Lowering.mapExact_of_leanB Fl hl) ⟨E.impl, E.within, ho⟩

end Substrait
