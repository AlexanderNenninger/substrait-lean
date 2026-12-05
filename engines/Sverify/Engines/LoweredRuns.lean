import Sverify.Engines.LeanExact
import Sverify.Engines.WrittenPlan
import Sverify.Engines.Sound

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

/-- **D77's trusted claim** (branch (i), ruling 343 J3): an engine runs the plan sverify
lowers for it, the plan with its relational shims written (`Rel.enginePlan`: aggregate
shims, then each sort key's NULL placement stated), then its expressions lowered
(`E.lower`). What `E` returns for `r` on `cat` is `out`, a result `E`'s table allows for that
plan with `E`'s own functions. It names `E.impl`, where D16's `Engine.Runs` lets any
functions the table allows stand in: `trusted-base.md` lists the rows and facts behind
`E.impl` per engine. It is true where reached, except at the renderings `trusted-base.md`
names (#2824). -/
def Engine.RunsWritten (E : Engine) (cat : Catalog) (r : Rel) (out : Relation) : Prop :=
  ∃ r', E.lower (r.enginePlan E.table cat) = some r' ∧ r'.AllowedI E.table E.impl cat out

/-- A table with a native `=` lowers the empty kind's guard to itself. -/
theorem Lowering.lowerEC_emptyGuard {p : Profile} {L : Lowering p} (heq : L.nativeBin .eq = true)
    (v n : Nat) : L.lowerEC (emptyGuard v n) = emptyGuard v n := by
  rw [emptyGuard, Lowering.lowerEC, Lowering.lowerEC_bin_native heq]
  rfl

/-- Every shim kind's guard is lowered to itself, where `=` is native (ruling 338 P1). -/
theorem Lowering.lowerEC_shimGuards {p : Profile} {L : Lowering p} (heq : L.nativeBin .eq = true) :
    ∀ k ∈ aggShimKinds, ∀ v h, L.lowerEC (k.guard v h) = k.guard v h := by
  intro k hk v h
  simp only [aggShimKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact Lowering.lowerEC_emptyGuard heq _ _
  · exact Lowering.lowerEC_emptyGuard heq _ _
  · rfl

/-- Every mapped expression of a plan `lowerRel?` lowers is lowered by the table. -/
theorem Lowering.lower_isSome_of_lowerRel? {p : Profile} {L : Lowering p} {r r' : Rel}
    (h : L.lowerRel? r = .ok r') : r' = r.mapExprs L.lowerE ∧
      ∀ e ∈ r.mappedExprs, (L.lower e).isSome := by
  simp only [Lowering.lowerRel?] at h
  split at h
  · rename_i hall
    simp only [Except.ok.injEq] at h
    exact ⟨h.symm, fun e he => List.all_eq_true.mp hall e he⟩
  · simp at h

/-- **Branch (i) of an engine's soundness** (D77, ruling 342 B2): for an engine whose
lowering is the table `L`, a result it runs for `r` (`Engine.RunsWritten`) is one its
approximate table allows for `r` with Lean's functions, where
* `E` lowers `r`'s written plan by `L` (`hE`; where the plan reaches only Lean-exact entries is
  enough, ruling 355 S5);
* `E`'s table keeps a key's stated placement and interpolates quantiles as modelled
  (decided of the table);
* `L`'s `=` is native, so it keeps the shims' guards (ruling 338 P1), and its value-blind
  entries are native (`Lowering.BlindNative`, ruling 340 F1);
* the plan clause `Engine.LoweredPlan` holds (decided per plan, ruling 340 W1);
* the plan's lowered expressions reach only Lean-exact entries (`Rel.leanB`, ruling 342 B1);
* the catalog meets the preconditions and `r` the size hypothesis (the data part). -/
theorem Engine.runsWritten_approx {E : Engine} {p : Profile} {L : Lowering p}
    (hn : E.table.HonoursNulls)
    (hq : ∀ b ∈ E.table.allows "agg.quant" "quantile_interp" [],
      b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF")
    (heq : L.nativeBin .eq = true) (hbn : L.BlindNative) (Fl : L.LeanFlags)
    {cat : Catalog} (hcat : cat.WF) {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row)
    (hF : ∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) {T : WindowKeys}
    (hT : T.SoundAllI E.table.approx cat) {tk : String → List Kind} (hk : cat.HasKinds tk)
    {r : Rel} (hE : E.lower (r.enginePlan E.table cat) =
      (L.lowerRel? (r.enginePlan E.table cat)).toOption)
    (hsm : r.SmallAllI E.table.approx cat)
    (hp : Engine.LoweredPlan E.table cat A F T tk L.lowerE r) (hl : r.leanB Fl = true)
    {out : Relation} (h : E.RunsWritten cat r out) :
    r.AllowedI E.table.approx Impl.lean cat out := by
  obtain ⟨r', hr', ho⟩ := h
  rw [hE] at hr'
  have hok : L.lowerRel? (r.enginePlan E.table cat) = .ok r' := by
    cases hc : L.lowerRel? (r.enginePlan E.table cat) <;> simp_all [Except.toOption]
  obtain ⟨rfl, hall⟩ := Lowering.lower_isSome_of_lowerRel? hok
  have hrl : ∀ e ∈ r.mappedExprs, (L.lower e).isSome := fun e he => by
    have := List.all_eq_true.mp hl e he
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hcw : (r.enginePlan E.table cat).mapExprs L.lowerE =
      (r.enginePlan E.table cat).mapExprs L.lowerEC :=
    Rel.mapExprs_congr fun e he => (Lowering.lowerEC_eq_lowerE (hall e he)).symm
  have hcr : r.mapExprs L.lowerE = r.mapExprs L.lowerEC :=
    Rel.mapExprs_congr fun e he => (Lowering.lowerEC_eq_lowerE (hrl e he)).symm
  have hp' : Engine.LoweredPlan E.table cat A F T tk L.lowerEC r := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    exact ⟨h1, h2, h3, hcr ▸ h4, hcr ▸ h5⟩
  have hx : Expr.MapExact L.lowerEC Impl.lean r.mappedExprs := fun e he row hi => by
    rw [Lowering.lowerEC_eq_lowerE (hrl e he)]
    exact Lowering.mapExact_of_leanB Fl hl e he row hi
  rw [hcw] at ho
  exact Rel.AllowedP.lowered hn hq hcat hA hF hT hk (fun _ => rfl) (Lowering.lowerEC_shimGuards heq)
    (Lowering.blindHom_lowerEC hbn) hsm hp' hx ⟨E.impl, E.within, ho⟩

/-! ## The two branches, joined (ruling 343) -/

/-- **Branch (i) of an engine's soundness** (D77): where `side₁` holds, every result the
engine runs for `r` (`Engine.RunsWritten`) is one its approximate table allows for `r`. -/
def Engine.SoundRuns (E : Engine) (side₁ : Catalog → Rel → Prop) : Prop :=
  ∀ {cat : Catalog} {r : Rel} {out : Relation}, side₁ cat r → E.RunsWritten cat r out →
    r.AllowedI E.table.approx Impl.lean cat out

/-- **Branch (i)'s side** for an engine whose lowering is the table `L` with flags `Fl`: the
data part (the catalog's preconditions, `r`'s size hypothesis over the approximate table),
and the plan part the checker decides (`Engine.loweredPlanB`, and `Rel.leanB`: only
Lean-exact entries reached). -/
def Engine.LoweredSide (E : Engine) {p : Profile} (L : Lowering p) (Fl : L.LeanFlags)
    (cat : Catalog) (r : Rel) : Prop :=
  ∃ (A : String → List AVal) (F : String → List Fact) (T : WindowKeys) (tk : String → List Kind),
    cat.WF ∧ (∀ tb, ∀ row ∈ (cat tb).rows, EnvMem (A tb) row) ∧
    (∀ tb, ∀ row ∈ (cat tb).rows, FactsHold (F tb) row) ∧ T.SoundAllI E.table.approx cat ∧
    cat.HasKinds tk ∧ r.SmallAllI E.table.approx cat ∧
    Engine.loweredPlanB E.table cat A F T tk L.lowerE r = true ∧ r.leanB Fl = true

/-- **Branch (i) holds for an engine whose lowering is a table**, given the table's
decided facts: stated NULL placement kept, quantiles interpolated as modelled, `=` and the
value-blind entries native. Each engine instantiates it in one line. -/
theorem Engine.soundRuns_of_table {E : Engine} {p : Profile} {L : Lowering p} (hn : E.table.HonoursNulls)
    (hq : ∀ b ∈ E.table.allows "agg.quant" "quantile_interp" [],
      b = "BETWEEN" ∨ b = "LINEAR" ∨ b = "LINEAR_DIFF")
    (heq : L.nativeBin .eq = true) (hbn : L.BlindNative) (Fl : L.LeanFlags)
    (hE : ∀ (r : Rel) (cat : Catalog), r.leanB Fl = true →
      E.lower (r.enginePlan E.table cat) = (L.lowerRel? (r.enginePlan E.table cat)).toOption) :
    E.SoundRuns (Engine.LoweredSide E L Fl) :=
  fun ⟨_, _, _, _, hcat, hA, hF, hT, hk, hsm, hp, hl⟩ hrun =>
    Engine.runsWritten_approx hn hq heq hbn Fl hcat hA hF hT hk (hE _ _ hl) hsm
      (Engine.loweredPlanB_iff.mp hp) hl hrun

/-- What branch `d` concludes for `r`: on (i) (`d = true`) every run's result is one the
approximate table allows; on (ii) the model's rows are a result the reference allows
(`Engine.Sound`). -/
def Engine.BranchClaim (E : Engine) (cat : Catalog) (r : Rel) : Bool → Prop
  | true => ∀ out, E.RunsWritten cat r out → r.AllowedI E.table.approx Impl.lean cat out
  | false => ∀ r', E.lower r = some r' → r.Allowed cat (r'.eval cat E.impl)

/-- The side of branch `d`. -/
def Engine.BranchSide (side₁ side₂ : Catalog → Rel → Prop) (cat : Catalog) (r : Rel) : Bool → Prop
  | true => side₁ cat r
  | false => side₂ cat r

/-- **The join** (ruling 343 J1): an engine sound on both branches is sound on the branch
the checker decides for the plan (`d`, which the report names). -/
theorem Engine.sound_join {E : Engine} {side₁ side₂ : Catalog → Rel → Prop}
    (h1 : E.SoundRuns side₁) (h2 : E.Sound side₂) {cat : Catalog} {r : Rel} :
    ∀ d : Bool, Engine.BranchSide side₁ side₂ cat r d → E.BranchClaim cat r d
  | true, hs => fun _ ho => h1 hs ho
  | false, hs => fun _ hl => h2 hl hs

/-- **A verified contract holds on the engine's run, on branch (i)** (ruling 343 J2): no
transfer hypothesis; the float side condition is over the approximate table. -/
theorem Engine.contract_sound_runsWritten {E : Engine} {side₁ : Catalog → Rel → Prop}
    (h1 : E.SoundRuns side₁) {cat : Catalog} (hcat : cat.WF) {S : String → List AVal}
    {pre : String → List Expr} {T : Rel} {es : List Expr} {mp : List Nat}
    (hS : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (S t) row)
    (hpre : ∀ t, ∀ row ∈ (cat t).rows, ∀ e ∈ pre t, (e.eval row).isTrue = true)
    (hT : T.WF cat) {q : Obs} {ctx : ObsCtx} (hq : q.rows = .multiset)
    (hsafe : T.FloatOpenSafeP q ctx E.table.approx cat) {sh : Nat → Option Shift}
    (hsh : ∀ i s, sh i = some s → s.Sound q ctx i)
    (hrob : ∀ j ∈ mp, (postExpr (T.arity cat) es j).robustB q ctx sh = true)
    (hQ : (Rel.emit (.project T (es.map (·.narrow sh))) mp).WF cat) {W : WindowKeys}
    (hW : W.SoundAll cat)
    (hproved : ((Rel.emit (.project T (es.map (·.narrow sh))) mp).aeval cat
      (fun t => tableEnv (S t) (pre t)) (fun t => (pre t).flatMap Expr.factsOf) W).all
        AVal.certainlyTrue = true)
    (hside : side₁ cat T) {out : Relation} (hrun : E.RunsWritten cat T out) :
    ∀ row ∈ postRows es mp out, ∀ v ∈ row, v = .bool true := by
  obtain ⟨t', ht', heq⟩ := hsafe out ⟨Impl.lean, Impl.lean_within _, h1 hside hrun⟩
  exact contract_sound_near hcat hS hpre hT hq hsh hrob hQ hW hproved ht' heq

/-- **A verified contract holds on the branch the checker decides** (ruling 343 J2): on (i)
on every run's result, with the float side over the approximate table; on (ii) on the
model's rows, as `Engine.contract_sound` states. -/
theorem Engine.contract_sound_join {E : Engine} {side₁ side₂ : Catalog → Rel → Prop}
    (h1 : E.SoundRuns side₁) (h2 : E.Sound side₂) {cat : Catalog} (hcat : cat.WF)
    {S : String → List AVal} {pre : String → List Expr} {T : Rel} {es : List Expr}
    {mp : List Nat} (hS : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (S t) row)
    (hpre : ∀ t, ∀ row ∈ (cat t).rows, ∀ e ∈ pre t, (e.eval row).isTrue = true)
    (hT : T.WF cat) {q : Obs} {ctx : ObsCtx} (hq : q.rows = .multiset) {sh : Nat → Option Shift}
    (hsh : ∀ i s, sh i = some s → s.Sound q ctx i)
    (hrob : ∀ j ∈ mp, (postExpr (T.arity cat) es j).robustB q ctx sh = true)
    (hQ : (Rel.emit (.project T (es.map (·.narrow sh))) mp).WF cat) {W : WindowKeys}
    (hW : W.SoundAll cat)
    (hproved : ((Rel.emit (.project T (es.map (·.narrow sh))) mp).aeval cat
      (fun t => tableEnv (S t) (pre t)) (fun t => (pre t).flatMap Expr.factsOf) W).all
        AVal.certainlyTrue = true) :
    ∀ d : Bool, Engine.BranchSide side₁ side₂ cat T d →
      (d = true → T.FloatOpenSafeP q ctx E.table.approx cat) →
      (d = false → T.FloatOpenSafe q ctx cat) →
      match d with
      | true => ∀ out, E.RunsWritten cat T out → ∀ row ∈ postRows es mp out, ∀ v ∈ row, v = .bool true
      | false => ∀ T', E.lower T = some T' →
          ∀ row ∈ postRows es mp (T'.eval cat E.impl), ∀ v ∈ row, v = .bool true
  | true, hs, ha, _ => fun _ hrun =>
    Engine.contract_sound_runsWritten h1 hcat hS hpre hT hq (ha rfl) hsh hrob hQ hW hproved hs hrun
  | false, hs, _, hf => fun _ hl =>
    Engine.contract_sound h2 hcat hS hpre hT hq (hf rfl) hsh hrob hQ hW hproved hl hs

end Substrait
