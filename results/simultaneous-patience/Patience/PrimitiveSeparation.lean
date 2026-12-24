module
public import Patience.PrimitiveMinorBasis
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Separation of integer pivot assignments in the final volume bound (§4) -/

namespace Patience.Primitive

open Matrix

/-- A normal matrix with orthonormal rows admits d pivot coordinates which determine
at most one integer assignment inside the given small ball, after the other coordinates
are fixed. Distances in the statement are squared Euclidean distances. -/
public theorem exists_separating_pivot {d h : ℕ} (hh : 0 < h) (U : Matrix (Fin d) (Fin h) ℝ)
    (hu : U*Uᵀ = 1) :
    ∃ f : Fin d ↪ Fin h, let V := U.submatrix id f
      V.det ≠ 0 ∧ ∀ (t : Fin d → ℝ) (x y : Fin d → ℤ),
      (∑ i, ((V *ᵥ (fun j => (x j : ℝ))) i + t i)^2) < 1/(9*(h:ℝ)^2) →
      (∑ i, ((V *ᵥ (fun j => (y j : ℝ))) i + t i)^2) < 1/(9*(h:ℝ)^2) → x = y := by
  have hU : U.rank = d := by
    have hl := Matrix.rank_mul_le_left U Uᵀ
    rw [hu, Matrix.rank_one, Fintype.card_fin] at hl
    exact le_antisymm (by simpa using U.rank_le_card_height) hl
  obtain ⟨f,hv,hw⟩ := exists_maximal_pivot U hU
  let V := U.submatrix id f
  let W := V⁻¹*U
  have hVV : W*Wᵀ = V⁻¹*V⁻¹ᵀ := by
    simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U,hu,Matrix.one_mul]
  have hg (i : Fin d) : ∑ j, (V⁻¹ i j)^2 ≤ h := by
    have hs : (∑ j, (V⁻¹ i j)^2) = ∑ j, (W i j)^2 := by
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,← sq] using (congrFun (congrFun hVV i) i).symm
    rw [hs]
    calc
      _ ≤ ∑ _j : Fin h, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have hm : |W i j| ≤ 1 := hw i j
        nlinarith [abs_nonneg (W i j),sq_abs (W i j),mul_nonneg (abs_nonneg (W i j)) (sub_nonneg.mpr hm)]
      _ = _ := by simp
  refine ⟨f,hv,?_⟩
  intro t x y hx hy
  let X : Fin d → ℝ := fun i => x i
  let Y : Fin d → ℝ := fun i => y i
  let P := V *ᵥ X + t
  let Q := V *ᵥ Y + t
  have hrecover : V⁻¹ *ᵥ (P-Q) = X-Y := by
    have he : P-Q = V *ᵥ (X-Y) := by dsimp [P,Q]; rw [Matrix.mulVec_sub]; abel
    rw [he,Matrix.mulVec_mulVec, V.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hv), Matrix.one_mulVec]
  have hquad : (∑ i, ((P-Q) i)^2) ≤
      2*(∑ i, (P i)^2)+2*(∑ i, (Q i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    change (P i-Q i)^2 ≤ _
    nlinarith [sq_nonneg (P i+Q i)]
  have H : (0:ℝ) < h := by exact_mod_cast hh
  have hd : (∑ i, ((P-Q) i)^2) < 4/(9*(h:ℝ)^2) := by
    change (∑ i, (P i)^2) < _ at hx
    change (∑ i, (Q i)^2) < _ at hy
    simp only [div_eq_mul_inv, one_mul] at hx hy ⊢
    linarith
  funext i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => V⁻¹ i j) (fun j => (P-Q) j)
  have he : (∑ j, V⁻¹ i j * (P-Q) j) = (x i : ℝ) - y i := congrFun hrecover i
  rw [he] at hcs
  have heq : ((x i : ℝ)-y i)^2 < 1 := by
    calc
      _ ≤ (∑ j, (V⁻¹ i j)^2) * ∑ j, ((P-Q) j)^2 := hcs
      _ ≤ (h:ℝ) * ∑ j, ((P-Q) j)^2 :=
        mul_le_mul_of_nonneg_right (hg i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ < (h:ℝ)*(4/(9*(h:ℝ)^2)) := mul_lt_mul_of_pos_left hd H
      _ ≤ 1 := by
        field_simp
        have hH : (1:ℝ) ≤ h := by exact_mod_cast hh
        nlinarith [sq_nonneg ((h:ℝ)-1)]
  have hInt : (x i-y i)^2 < (1 : ℤ) := by exact_mod_cast heq
  have hz : (x i-y i)^2 = 0 := by have := sq_nonneg (x i-y i); omega
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hz)

end Patience.Primitive
