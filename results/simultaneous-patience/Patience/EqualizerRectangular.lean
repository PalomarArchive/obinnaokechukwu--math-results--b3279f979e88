module
public import Patience.EqualizerBorder
public import Patience.Rank
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # Rectangular extension
Padding the shorter game with zero rows or constant-q columns preserves all
optimal strategies (including uniqueness) when the core value lies strictly
between zero and q. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]

/-- Extend a strategy by zero on the additional actions. -/
@[expose] public def padZeros (α : Type*) (x : ι → ℝ) : ι ⊕ α → ℝ :=
  Sum.elim x (fun _ => 0)

/-- New rows have zero payoffs. -/
@[expose] public def extendRows (α : Type*) (G : Matrix ι κ ℝ) : Matrix (ι ⊕ α) κ ℝ :=
  fun i => Sum.elim (fun a => G a) (fun _ _ => 0) i

/-- New columns have constant payoff q. -/
@[expose] public def extendCols (α : Type*) (q : ℝ) (G : Matrix ι κ ℝ) : Matrix ι (κ ⊕ α) ℝ :=
  fun i => Sum.elim (G i) (fun _ => q)

public theorem isMixed_padZeros_iff (x : ι → ℝ) : IsMixed (padZeros α x) ↔ IsMixed x := by
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨fun i => hp (.inl i), by simpa [padZeros, Fintype.sum_sum_type] using hs⟩
  · rintro ⟨hp,hs⟩
    refine ⟨fun i => ?_, by simpa [padZeros,Fintype.sum_sum_type] using hs⟩
    cases i with
    | inl i => exact hp i
    | inr i => exact le_rfl

private theorem dot_le_of_col {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (hx : IsMixed x) (hc : ColGuarantee G y v) : x ⬝ᵥ (G *ᵥ y) ≤ v := by
  calc
    _ ≤ ∑ i, x i * v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hx.1 i)
    _ = v := by rw [← Finset.sum_mul, hx.2, one_mul]

private theorem le_dot_of_row {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (hy : IsMixed y) (hr : RowGuarantee G x v) : v ≤ (x ᵥ* G) ⬝ᵥ y := by
  calc
    v = ∑ j, v * y j := by rw [← Finset.mul_sum, hy.2, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (hy.1 j)

/-- Strictly inferior pure rows receive zero mass in every optimal row strategy. -/
public theorem zero_mass_row {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x y v) {i : ι} (hi : (G *ᵥ y) i < v) : x i = 0 := by
  obtain ⟨hx, hy, hr, hc⟩ := h
  have he : x ⬝ᵥ (G *ᵥ y) = v := le_antisymm (dot_le_of_col hx hc)
    ((le_dot_of_row hy hr).trans_eq (dotProduct_mulVec ..).symm)
  have ht : ∑ a, x a * (v - (G *ᵥ y) a) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
    exact sub_eq_zero.mpr he.symm
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ Finset.univ) => mul_nonneg (hx.1 a) (sub_nonneg.mpr (hc a)))).mp ht i
      (Finset.mem_univ i)
  exact (mul_eq_zero.mp hh).resolve_right (sub_pos.mpr hi).ne'

/-- Strictly inferior pure columns receive zero mass in every optimal column strategy. -/
public theorem zero_mass_col {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (h : SaddleAt G x y v) {j : κ} (hj : v < (x ᵥ* G) j) : y j = 0 := by
  obtain ⟨hx, hy, hr, hc⟩ := h
  have he : (x ᵥ* G) ⬝ᵥ y = v := le_antisymm
    ((dotProduct_mulVec ..).symm.le.trans (dot_le_of_col hx hc)) (le_dot_of_row hy hr)
  have ht : ∑ a, ((x ᵥ* G) a - v) * y a = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hy.2, mul_one]
    exact sub_eq_zero.mpr he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ Finset.univ) => mul_nonneg (sub_nonneg.mpr (hr a)) (hy.1 a))).mp ht j
      (Finset.mem_univ j)
  exact (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hj).ne'

omit [Fintype κ] in
private theorem padZeros_vecMul (x : ι → ℝ) (G : Matrix ι κ ℝ) (j : κ) :
    (padZeros α x ᵥ* extendRows α G) j = (x ᵥ* G) j := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, padZeros, extendRows]

omit [Fintype ι] [Fintype α] in
private theorem extendRows_mulVec_zero (G : Matrix ι κ ℝ) (y : κ → ℝ) (i : α) :
    (extendRows α G *ᵥ y) (.inr i) = 0 := by simp [mulVec, dotProduct, extendRows]

omit [Fintype ι] in
private theorem mulVec_padZeros (y : κ → ℝ) (G : Matrix ι κ ℝ) (q : ℝ) (i : ι) :
    (extendCols α q G *ᵥ padZeros α y) i = (G *ᵥ y) i := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, padZeros, extendCols]

omit [Fintype κ] [Fintype α] in
private theorem vecMul_extendCols_q (G : Matrix ι κ ℝ) (x : ι → ℝ) (hx : IsMixed x) (q : ℝ) (j : α) :
    (x ᵥ* extendCols α q G) (.inr j) = q := by
  simp [vecMul, dotProduct, extendCols, ← Finset.sum_mul, hx.2]

public theorem saddleAt_extendRows_pad {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {v : ℝ}
    (hv : 0 ≤ v) : SaddleAt (extendRows α G) (padZeros α x) y v ↔ SaddleAt G x y v := by
  constructor
  · rintro ⟨hx, hy, hr, hc⟩
    exact ⟨(isMixed_padZeros_iff (α := α) _).mp hx, hy,
      fun j => by simpa only [padZeros_vecMul] using hr j, fun i => hc (.inl i)⟩
  · rintro ⟨hx, hy, hr, hc⟩
    refine ⟨(isMixed_padZeros_iff (α := α) _).mpr hx, hy, fun j => by simpa only [padZeros_vecMul] using hr j, ?_⟩
    intro i; cases i with
    | inl i => exact hc i
    | inr i => simpa [extendRows_mulVec_zero] using hv

public theorem saddleAt_extendCols_pad {G : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {q v : ℝ}
    (hv : v ≤ q) : SaddleAt (extendCols α q G) x (padZeros α y) v ↔ SaddleAt G x y v := by
  constructor
  · rintro ⟨hx, hy, hr, hc⟩
    exact ⟨hx, (isMixed_padZeros_iff (α := α) _).mp hy, fun j => hr (.inl j),
      fun i => by simpa only [mulVec_padZeros] using hc i⟩
  · rintro ⟨hx, hy, hr, hc⟩
    refine ⟨hx, (isMixed_padZeros_iff (α := α) _).mpr hy, ?_, fun i => by simpa only [mulVec_padZeros] using hc i⟩
    intro j; cases j with
    | inl j => exact hr j
    | inr j => simpa [vecMul_extendCols_q G x hx] using hv

/-- Every equilibrium in the zero-row extension is the zero extension of a
core equilibrium, and conversely. In particular no optimal row strategy can
put mass on any added action. -/
public theorem saddleAt_extendRows_iff {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v : ℝ}
    (h₀ : SaddleAt G x₀ y₀ v) (hv : 0 < v) (x : ι ⊕ α → ℝ) (y : κ → ℝ) (w : ℝ) :
    SaddleAt (extendRows α G) x y w ↔
    w = v ∧ x = padZeros α (fun i => x (.inl i)) ∧
    SaddleAt G (fun i => x (.inl i)) y v := by
  have h₁ := (saddleAt_extendRows_pad (α := α) hv.le).mpr h₀
  constructor
  · intro h
    have he : w = v := le_antisymm (guarantee_le h.1 h₁.2.1 h.2.2.1 h₁.2.2.2)
      (guarantee_le h₁.1 h.2.1 h₁.2.2.1 h.2.2.2)
    subst w
    have hz : x = padZeros α (fun i => x (.inl i)) := by
      funext j; cases j with
      | inl _ => rfl
      | inr j =>
        apply zero_mass_row (G := extendRows α G) (y := y₀) (v := v)
          ⟨h.1, h₀.2.1, h.2.2.1, h₁.2.2.2⟩
        rwa [extendRows_mulVec_zero]
    exact ⟨rfl,hz,(saddleAt_extendRows_pad hv.le).mp (hz ▸ h)⟩
  · rintro ⟨rfl, hz, hg⟩
    simpa only [← hz] using (saddleAt_extendRows_pad (α := α) hv.le).mpr hg

/-- Constant-q column extension, including uniqueness and value preservation. -/
public theorem saddleAt_extendCols_iff {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v q : ℝ}
    (h₀ : SaddleAt G x₀ y₀ v) (hv : v < q) (x : ι → ℝ) (y : κ ⊕ α → ℝ) (w : ℝ) :
    SaddleAt (extendCols α q G) x y w ↔
    w = v ∧ y = padZeros α (fun i => y (.inl i)) ∧
    SaddleAt G x (fun i => y (.inl i)) v := by
  have h₁ := (saddleAt_extendCols_pad (α := α) hv.le).mpr h₀
  constructor
  · intro h
    have he : w = v := le_antisymm (guarantee_le h.1 h₁.2.1 h.2.2.1 h₁.2.2.2)
      (guarantee_le h₁.1 h.2.1 h₁.2.2.1 h.2.2.2)
    subst w
    have hz : y = padZeros α (fun i => y (.inl i)) := by
      funext j; cases j with
      | inl _ => rfl
      | inr j =>
        apply zero_mass_col (G := extendCols α q G) (x := x₀) (v := v)
          ⟨h₀.1, h.2.1, h₁.2.2.1, h.2.2.2⟩
        rwa [vecMul_extendCols_q G x₀ h₀.1]
    exact ⟨rfl,hz,(saddleAt_extendCols_pad hv.le).mp (hz ▸ h)⟩
  · rintro ⟨rfl, hz, hg⟩
    simpa only [← hz] using (saddleAt_extendCols_pad (α := α) hv.le).mpr hg

omit [Fintype ι] [Fintype κ] [Fintype α] in
public theorem extendRows_grid (q : ℕ) (G : Matrix ι κ ℝ) (hG : IsPayoffGrid q G) :
    IsPayoffGrid q (extendRows α G) := by
  intro i j; cases i with
  | inl i => exact hG i j
  | inr _ => exact ⟨0, Nat.zero_le _, by simp [extendRows]⟩

omit [Fintype ι] [Fintype κ] [Fintype α] in
public theorem extendCols_grid (q : ℕ) (G : Matrix ι κ ℝ) (hG : IsPayoffGrid q G) :
    IsPayoffGrid q (extendCols α q G) := by
  intro i j; cases j with
  | inl j => exact hG i j
  | inr _ => exact ⟨q, le_rfl, rfl⟩

/-- An optimal extended row strategy has exactly the core list, including multiplicities. -/
public theorem extendRows_positiveCoords {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v : ℝ}
    (h₀ : SaddleAt G x₀ y₀ v) (hv : 0 < v) {x : ι ⊕ α → ℝ} {y : κ → ℝ} {w : ℝ}
    (h : SaddleAt (extendRows α G) x y w) :
    positiveCoords x = positiveCoords (fun i => x (.inl i)) := by
  exact (congrArg positiveCoords ((saddleAt_extendRows_iff h₀ hv x y w).mp h).2.1).trans
    (positiveCoords_padZeros (fun i => x (.inl i)))

/-- An optimal extended column strategy has exactly the original list. -/
public theorem extendCols_positiveCoords {G : Matrix ι κ ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ} {v q : ℝ}
    (h₀ : SaddleAt G x₀ y₀ v) (hv : v < q) {x : ι → ℝ} {y : κ ⊕ α → ℝ} {w : ℝ}
    (h : SaddleAt (extendCols α q G) x y w) :
    positiveCoords y = positiveCoords (fun i => y (.inl i)) := by
  exact (congrArg positiveCoords ((saddleAt_extendCols_iff h₀ hv x y w).mp h).2.1).trans
    (positiveCoords_padZeros (fun i => y (.inl i)))

end Patience
