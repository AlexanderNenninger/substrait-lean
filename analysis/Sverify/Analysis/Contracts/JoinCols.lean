import Sverify.Analysis.Contracts.Facts

/-!
# Join conditions that determine columns

The column pairs an equality condition equates (`Expr.eqCols`), and when a
join condition determines columns of its right side from its left
(`determinedCol`, `determines_sound`). `Keys` derives a join's keys from them,
and the abstract interpreter bounds a join whose condition determines a key of
its right side by its left side's rows (`Rel.maxRowsK`).
-/

namespace Substrait

/-- Column pairs `(i, j)` such that, on rows where `e` is TRUE, `i` determines
`j` and `j` determines `i` (`$i + c₁ = $j + c₂`). -/
def Expr.eqCols : Expr → List (Nat × Nat)
  | .bin .and p q => p.eqCols ++ q.eqCols
  | .bin .eq t₁ t₂ =>
      match t₁.linTerm, t₂.linTerm with
      | some (i, _), some (j, _) => [(i, j)]
      | _, _ => []
  | _ => []


variable [Boxes.Ambient]
theorem add_int_congr {x y : Value} {c : Int} (h : x.canonV = y.canonV) :
    BinFn.apply .add x (.int c) = BinFn.apply .add y (.int c) := by
  cases x <;> cases y <;> simp_all [BinFn.apply, Value.canonV]

theorem int_add_congr {x y : Value} {c : Int} (h : x.canonV = y.canonV) :
    BinFn.apply .add (.int c) x = BinFn.apply .add (.int c) y := by
  cases x <;> cases y <;> simp_all [BinFn.apply, Value.canonV]

theorem sub_int_congr {x y : Value} {c : Int} (h : x.canonV = y.canonV) :
    BinFn.apply .sub x (.int c) = BinFn.apply .sub y (.int c) := by
  cases x <;> cases y <;> simp_all [BinFn.apply, Value.canonV]

/-- Adding an integer gives no double, so `canonV` leaves it. -/
theorem add_int_canonV {x : Value} {c : Int} :
    (BinFn.apply .add x (.int c)).canonV = BinFn.apply .add x (.int c) := by
  cases x <;> simp [BinFn.apply, Value.canonV]

theorem int_add_canonV {x : Value} {c : Int} :
    (BinFn.apply .add (.int c) x).canonV = BinFn.apply .add (.int c) x := by
  cases x <;> simp [BinFn.apply, Value.canonV]

theorem sub_int_canonV {x : Value} {c : Int} :
    (BinFn.apply .sub x (.int c)).canonV = BinFn.apply .sub x (.int c) := by
  cases x <;> simp [BinFn.apply, Value.canonV]

/-- A linear term reads its column only up to `canonV`. -/
theorem Expr.linTerm_congr {t : Expr} {i : Nat} {c : Int} {r r' : Row}
    (h : t.linTerm = some (i, c)) (hi : (r.getD i .null).canonV = (r'.getD i .null).canonV) :
    (t.eval r).canonV = (t.eval r').canonV := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hi
  rcases Expr.linTerm_spec h with ⟨rfl, rfl⟩ | rfl | rfl | rfl
  · simpa [eval, List.getD_eq_getElem?_getD] using hi
  · simp only [eval, List.getD_eq_getElem?_getD]; rw [add_int_congr hi]
  · simp only [eval, List.getD_eq_getElem?_getD]; rw [int_add_congr hi]
  · simp only [eval, List.getD_eq_getElem?_getD]; rw [sub_int_congr hi]

theorem add_lit_inj {v w : Value} {c : Int} (he : BinFn.apply .add v (.int c) = BinFn.apply .add w (.int c))
    (hn : BinFn.apply .add v (.int c) ≠ .null) : v = w := by
  cases v <;> cases w <;> simp_all [BinFn.apply]

theorem lit_add_inj {v w : Value} {c : Int} (he : BinFn.apply .add (.int c) v = BinFn.apply .add (.int c) w)
    (hn : BinFn.apply .add (.int c) v ≠ .null) : v = w := by
  cases v <;> cases w <;> simp_all [BinFn.apply]

theorem sub_lit_inj {v w : Value} {c : Int} (he : BinFn.apply .sub v (.int c) = BinFn.apply .sub w (.int c))
    (hn : BinFn.apply .sub v (.int c) ≠ .null) : v = w := by
  cases v <;> cases w <;> simp_all [BinFn.apply] <;> omega

/-- A linear term with a non-NULL value pins down its column, up to `canonV`. -/
theorem Expr.linTerm_inj {t : Expr} {j : Nat} {c : Int} {r r' : Row}
    (h : t.linTerm = some (j, c)) (he : (t.eval r).canonV = (t.eval r').canonV)
    (hn : t.eval r ≠ .null) :
    (r.getD j .null).canonV = (r'.getD j .null).canonV := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases Expr.linTerm_spec h with ⟨rfl, rfl⟩ | rfl | rfl | rfl
  · simpa [eval] using he
  · simp only [eval, add_int_canonV, List.getD_eq_getElem?_getD] at he hn
    exact congrArg Value.canonV (add_lit_inj he hn)
  · simp only [eval, int_add_canonV, List.getD_eq_getElem?_getD] at he hn
    exact congrArg Value.canonV (lit_add_inj he hn)
  · simp only [eval, sub_int_canonV, List.getD_eq_getElem?_getD] at he hn
    exact congrArg Value.canonV (sub_lit_inj he hn)

theorem Expr.eqCols_det {e : Expr} {r r' : Row} (ht : (e.eval r).isTrue = true)
    (ht' : (e.eval r').isTrue = true) :
    ∀ p ∈ e.eqCols,
      ((r.getD p.1 .null).canonV = (r'.getD p.1 .null).canonV →
        (r.getD p.2 .null).canonV = (r'.getD p.2 .null).canonV) ∧
      ((r.getD p.2 .null).canonV = (r'.getD p.2 .null).canonV →
        (r.getD p.1 .null).canonV = (r'.getD p.1 .null).canonV) := by
  fun_induction Expr.eqCols e
  case case1 p q ihp ihq =>
    simp only [eval, BinFn.apply, isTrue_and3, Bool.and_eq_true] at ht ht'
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ihp ht.1 ht'.1 x hx
    · exact ihq ht.2 ht'.2 x hx
  case case2 t₁ t₂ i c₁ j c₂ h₂ h₁ =>
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨he, hn⟩ := eq_true_same (by simpa [eval] using ht)
    obtain ⟨he', _⟩ := eq_true_same (by simpa [eval] using ht')
    constructor
    · intro hi
      have := Expr.linTerm_congr h₁ hi
      exact Expr.linTerm_inj h₂ (by rw [← he, this, he'])
        fun h0 => hn (Value.canonV_eq_null.mp (he.trans (Value.canonV_eq_null.mpr h0)))
    · intro hj
      have := Expr.linTerm_congr h₂ hj
      exact Expr.linTerm_inj h₁ (by rw [he, this, ← he']) hn
  all_goals (intro x hx; simp_all)

/-- Does `on` determine the right side's columns `kb` (shifted by `n`) from
left-side columns? -/
def determinedCol (on : Expr) (n c : Nat) : Bool :=
  on.eqCols.any fun (i, j) => (i < n && j == n + c) || (j < n && i == n + c)

def determines (on : Expr) (n : Nat) (kb : List Nat) : Bool := kb.all (determinedCol on n)

theorem determines_sound {on : Expr} {n : Nat} {kb : List Nat} {x y y' : Row}
    (hd : determines on n kb = true) (hx : x.length = n)
    (ht : (on.eval (x ++ y)).isTrue = true) (ht' : (on.eval (x ++ y')).isTrue = true) :
    keyOf kb y = keyOf kb y' := by
  simp only [determines, determinedCol, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  simp only [keyOf, List.map_inj_left]
  intro c hc
  obtain ⟨⟨i, j⟩, hp, hij⟩ := hd c hc
  have hdet := Expr.eqCols_det ht ht' (i, j) hp
  rw [← getD_append_right' (x := x) c, ← getD_append_right' (x := x) c, hx]
  rcases hij with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
  · exact hdet.1 (by rw [getD_append_left' (hx ▸ hi), getD_append_left' (hx ▸ hi)])
  · exact hdet.2 (by rw [getD_append_left' (hx ▸ hj), getD_append_left' (hx ▸ hj)])

omit [Boxes.Ambient] in
theorem length_le_one_of_pairwise_false {α : Type} :
    ∀ {l : List α}, l.Pairwise (fun _ _ => False) → l.length ≤ 1
  | [], _ | [_], _ => by simp
  | _ :: b :: _, h => ((List.pairwise_cons.1 h).1 b (List.mem_cons_self ..)).elim

omit [Boxes.Ambient] in
theorem length_flatMap_le {α β : Type} {f : α → List β} {k : Nat} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).length ≤ k) → (l.flatMap f).length ≤ l.length * k
  | [], _ => by simp
  | x :: l, h => by
    have := length_flatMap_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- On a key of the right side that the condition determines, a left row has
at most one partner. -/
theorem partners_le_one {B : Relation} {n : Nat} {on : Expr} {kb : List Nat} {x : Row}
    (hx : x.length = n) (hkB : KeyOn kb B) (hd : determines on n kb = true) :
    ((B.map (x ++ ·)).filter fun row => (on.eval row).isTrue).length ≤ 1 := by
  apply length_le_one_of_pairwise_false
  rw [List.pairwise_filter, List.pairwise_map]
  exact hkB.imp fun hne ht ht' => hne (determines_sound hd hx ht ht')

end Substrait
