module
public import Patience.PrimitiveVolume
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Orthogonal projection and sparse perturbation estimates (§4) -/

namespace Patience.Primitive

open Matrix

/-- Bessel's inequality for the selected columns of the unnormalized Hadamard matrix. -/
public theorem hadamard_projection_le {h m : ℕ} (hh : 0 < h) (H : Matrix (Fin h) (Fin m) ℝ)
    (horth : Hᵀ * H = (h : ℝ) • 1) (v : Fin h → ℝ) :
    (∑ i, (Hᵀ.mulVec v i)^2) ≤ (h : ℝ) * ∑ i, (v i)^2 := by
  let w := Hᵀ *ᵥ v
  let z := H *ᵥ w
  have hz : Hᵀ *ᵥ z = (h : ℝ) • w := by
    simp [z, Matrix.mulVec_mulVec, horth, Matrix.smul_mulVec]
  have hcross : v ⬝ᵥ z = w ⬝ᵥ w := by
    rw [show z = H *ᵥ w from rfl, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hz2 : z ⬝ᵥ z = (h : ℝ)*(w ⬝ᵥ w) := by
    calc
      _ = (Hᵀ *ᵥ z) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]; exact Matrix.dotProduct_mulVec _ _ _
      _ = _ := by rw [hz, smul_dotProduct]; rfl
  have hpos : 0 ≤ ((h : ℝ) • v - z) ⬝ᵥ ((h : ℝ) • v - z) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hcross, dotProduct_comm z v, hz2] at hpos
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have ht : w ⬝ᵥ w ≤ (h : ℝ) * (v ⬝ᵥ v) := by
    apply le_of_mul_le_mul_left (a := (h : ℝ)) _ hr
    linarith
  simpa only [dotProduct, ← sq] using ht

/-- The squared Euclidean operator bound from simultaneous absolute row/column sum
bounds. The rows and columns need not have the same length. -/
public theorem sparse_operator_le {h m : ℕ} (E : Matrix (Fin h) (Fin m) ℝ)
    (r : ℝ) (hr : 0 ≤ r) (rows : ∀ i, ∑ j, |E i j| ≤ r) (cols : ∀ j, ∑ i, |E i j| ≤ r)
    (v : Fin m → ℝ) : (∑ i, (E.mulVec v i)^2) ≤ r^2 * ∑ j, (v j)^2 := by
  have hrow (i : Fin h) : (E.mulVec v i)^2 ≤ r * ∑ j, |E i j| *(v j)^2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
      (f := fun j => |E i j|) (g := fun j => |E i j| *(v j)^2)
      (r := fun j => E i j*v j) (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
      (fun j _ => by rw [mul_pow, ← mul_assoc, ← sq, sq_abs])
    exact hcs.trans (mul_le_mul_of_nonneg_right (rows i) (Finset.sum_nonneg fun _ _ => by positivity))
  calc
    _ ≤ ∑ i, r * ∑ j, |E i j| * (v j)^2 := Finset.sum_le_sum fun i _ => hrow i
    _ = r * ∑ j, (∑ i, |E i j|) * (v j)^2 := by rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ r * ∑ j, r * (v j)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)) hr
    _ = _ := by rw [← Finset.mul_sum]; ring

end Patience.Primitive
