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

/-! ## The two branches, joined (ruling 343) -/

/-- **Branch (i) of an engine's soundness** (D77): where `side₁` holds, every result the
engine runs for `r` (`Engine.RunsWritten`) is one its approximate table allows for `r`. -/
def Engine.SoundRuns (E : Engine) (side₁ : Catalog → Rel → Prop) : Prop :=
  ∀ {cat : Catalog} {r : Rel} {out : Relation}, side₁ cat r → E.RunsWritten cat r out →
    r.AllowedI E.table.approx Impl.lean cat out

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
