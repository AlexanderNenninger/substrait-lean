import Sverify.Engines.LoweringRaises
import Sverify.Analysis.Contracts.Sound

/-!
# Exact where the operands' bounds say so (ruling 296)

A one-sided entry raises where the reference has a value, Polars's decimal product past
`2¹²⁶` (`Polars.dmulEntry`). Where Safety's abstract values (`Rel.aeval`, `Expr.abs`) bound
its operands below that, it cannot raise there: the plan is lowered exactly on the rows the
reference evaluates it on. `Rel.ExactOnAB` checks it per node, from the node's input's
description; the bound itself is the engine's (`safe`). The walk (`Rel.ExactOnABWith`) takes the
check of a projection's expressions, so an engine can accept more there.
-/

namespace Substrait

variable [Boxes.Ambient]

/-- `Lowering.exactOn` with the operands' abstract values under `env`: a binary entry that is
not exact counts as exact where `safe` holds of its operands' descriptions (ruling 296).
A lambda's body reads its own rows, so it must be exact as it is. -/
def Lowering.exactOnA {p : Profile} (L : Lowering p) (safe : BinFn → AVal → AVal → Bool)
    (env : List AVal) : Expr → Bool
  | .lit _ | .field _ => true
  | .un f a => (L.un f).all (·.exact) && L.exactOnA safe env a
  | .bin f a b =>
    ((L.bin f).all (·.exact) || ((L.bin f).isSome && safe f (a.abs env) (b.abs env))) &&
      L.exactOnA safe env a && L.exactOnA safe env b
  | .ifThen c t e => L.exactOnA safe env c && L.exactOnA safe env t && L.exactOnA safe env e
  | .hof _ l b => L.exactOnA safe env l && L.exactOn b

/-- The walk of `Rel.ExactOnAB`, with `proj` checking a projection's expressions, given the
projection's input and its description: a filter's condition and an aggregate's keys and
measures by `Lowering.exactOnA`, a join's condition by `Lowering.exactOn`. -/
def Rel.ExactOnABWith {p : Profile} (L : Lowering p) (safe : BinFn → AVal → AVal → Bool)
    (cat : Catalog) (A : String → List AVal) (F : String → List Fact) (T : WindowKeys)
    (proj : Rel → List AVal → Expr → Bool) : Rel → Bool
  | .read _ | .values _ _ => true
  | .filter r c =>
    L.exactOnA safe (r.aeval cat A F T) c && r.ExactOnABWith L safe cat A F T proj
  | .project r es =>
    es.all (proj r (r.aeval cat A F T)) && r.ExactOnABWith L safe cat A F T proj
  | .aggregate r gs ms =>
    (gs ++ ms.flatMap Measure.exprs).all (L.exactOnA safe (r.aeval cat A F T)) &&
      r.ExactOnABWith L safe cat A F T proj
  | .emit r _ | .fetch r _ _ | .orderBy r _ | .distinct r | .unnest r _ | .window r _ _ _ =>
    r.ExactOnABWith L safe cat A F T proj
  | .cross a b | .unionAll a b =>
    a.ExactOnABWith L safe cat A F T proj && b.ExactOnABWith L safe cat A F T proj
  | .join a b _ on | .semi a b _ on =>
    L.exactOn on && a.ExactOnABWith L safe cat A F T proj &&
      b.ExactOnABWith L safe cat A F T proj

/-- **Every expression of the plan is lowered exactly on the rows it is evaluated on**, by
its node's input's description (`Rel.aeval`): a filter's condition, a projection's
expressions and an aggregate's keys and measures by `Lowering.exactOnA`, a join's
condition by `Lowering.exactOn` (ruling 296 keeps the check to the nodes the contracts
need). -/
def Rel.ExactOnAB {p : Profile} (L : Lowering p) (safe : BinFn → AVal → AVal → Bool)
    (cat : Catalog) (A : String → List AVal) (F : String → List Fact) (T : WindowKeys)
    (r : Rel) : Bool :=
  r.ExactOnABWith L safe cat A F T fun _ env => L.exactOnA safe env

/-- **What `safe` promises** (ruling 296): an entry agrees with the reference on operands the
abstract values `safe` accepts describe. The engine proves it of its own `safe`. -/
def Lowering.SafeAgrees {p : Profile} (L : Lowering p) (safe : BinFn → AVal → AVal → Bool) :
    Prop :=
  ∀ f en ea eb x y, L.bin f = some en → safe f ea eb = true → ea.Mem x → eb.Mem y →
    (en.onDbl = true → x.dbl = true ∧ y.dbl = true) →
    (en.tmpl.evalP p [x, y]).Agree (Profile.reference.bin f x y)

/-- An expression `exactOnA` accepts under `env` is exact on every row `env` describes:
each operand's value lies in its abstract value (`Expr.abs_sound`). -/
theorem Lowering.exactRow_of_exactOnA {p : Profile} {L : Lowering p}
    {safe : BinFn → AVal → AVal → Bool} (hs : L.SafeAgrees safe) {env : List AVal} {row : Row}
    (hm : EnvMem env row) : ∀ {e : Expr}, L.exactOnA safe env e = true → L.ExactRow e row
  | .lit _, _ | .field _, _ => trivial
  | .un _ _, h => by
    simp only [exactOnA, Bool.and_eq_true] at h; exact ⟨h.1, exactRow_of_exactOnA hs hm h.2⟩
  | .bin f a b, h => by
    simp only [exactOnA, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨fun en hen hd => ?_, exactRow_of_exactOnA hs hm h.1.2, exactRow_of_exactOnA hs hm h.2⟩
    rcases h.1.1 with hx | ⟨_, hsf⟩
    · exact en.agree_exact (by simpa [hen] using hx) _ _ hd
    · exact hs f en _ _ _ _ hen hsf (Expr.abs_sound hm a) (Expr.abs_sound hm b) hd
  | .ifThen _ _ _, h => by
    simp only [exactOnA, Bool.and_eq_true] at h
    exact ⟨exactRow_of_exactOnA hs hm h.1.1, exactRow_of_exactOnA hs hm h.1.2,
      exactRow_of_exactOnA hs hm h.2⟩
  | .hof _ _ _, h => by
    simp only [exactOnA, Bool.and_eq_true] at h; exact ⟨exactRow_of_exactOnA hs hm h.1, h.2⟩

/-- **A plan `Rel.ExactOnAB` accepts is exact on the rows it evaluates each expression on**:
each node's input rows are described by its abstract values (`Rel.aeval_sound`), where the
inputs are described by `A` and `F` and the windows by `T`. -/
theorem Rel.exprRowsAt_of_exactOnAB {p : Profile} {L : Lowering p}
    {safe : BinFn → AVal → AVal → Bool} (hs : L.SafeAgrees safe) {cat : Catalog} (hcat : cat.WF)
    {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {T : WindowKeys} (hT : T.SoundAll cat) :
    ∀ {r : Rel}, r.WF cat → r.ExactOnAB L safe cat A F T = true →
      r.ExprRowsAt (fun e row => L.ExactRow e row) cat
  | .read _, _, _ | .values _ _, _, _ => trivial
  | .filter r _, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.2, fun row hr =>
      L.exactRow_of_exactOnA hs (Rel.aeval_sound (sz := false) hcat hA hF hT hw.1 (by simp) row hr) h.1⟩
  | .project r _, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.2, fun row hr e he =>
      L.exactRow_of_exactOnA hs (Rel.aeval_sound (sz := false) hcat hA hF hT hw.1 (by simp) row hr) (h.1 e he)⟩
  | .aggregate r _ _, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.2, fun row hr e he =>
      L.exactRow_of_exactOnA hs (Rel.aeval_sound (sz := false) hcat hA hF hT hw.1 (by simp) row hr) (h.1 e he)⟩
  | .emit r _, hw, h | .orderBy r _, hw, h | .unnest r _, hw, h | .window r _ _ _, hw, h =>
    exprRowsAt_of_exactOnAB (r := r) hs hcat hA hF hT hw.1 h
  | .distinct r, hw, h | .fetch r _ _, hw, h => exprRowsAt_of_exactOnAB (r := r) hs hcat hA hF hT hw h
  | .cross a b, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.1,
      exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.2 h.2⟩
  | .unionAll a b, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.1,
      exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.2.1 h.2⟩
  | .join a b _ _, hw, h | .semi a b _ _, hw, h => by
    simp only [Rel.ExactOnAB, Rel.ExactOnABWith, Bool.and_eq_true] at h
    exact ⟨exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.1 h.1.2,
      exprRowsAt_of_exactOnAB hs hcat hA hF hT hw.2.1 h.2,
      fun _ _ _ _ => L.exactRow_of_exactOn h.1.1 _⟩

/-- **A plan the partial table lowers raises only where the reference may**, where its
one-sided entries' operands are bounded by Safety's abstract values (`Rel.ExactOnAB`, ruling
296): `Lowering.lowerRel?_raises_at` on the rows the reference evaluates each expression on. -/
theorem Lowering.lowerRel?_raises_bounds {p : Profile} {L : Lowering p} (hN : L.NoneOnDbl)
    {safe : BinFn → AVal → AVal → Bool} (hs : L.SafeAgrees safe) {cat : Catalog} (hcat : cat.WF)
    {A : String → List AVal} {F : String → List Fact}
    (hA : ∀ t, ∀ row ∈ (cat t).rows, EnvMem (A t) row)
    (hF : ∀ t, ∀ row ∈ (cat t).rows, FactsHold (F t) row) {T : WindowKeys} (hT : T.SoundAll cat)
    {r r' : Rel} (hw : r.WF cat) (hx : r.ExactOnAB L safe cat A F T = true)
    (hr : L.lowerRel? r = .ok r') (h : r'.Raises p cat) : r.Raises Profile.reference cat :=
  L.lowerRel?_raises_at hN (Rel.exprRowsAt_of_exactOnAB hs hcat hA hF hT hw hx) hr h

end Substrait
