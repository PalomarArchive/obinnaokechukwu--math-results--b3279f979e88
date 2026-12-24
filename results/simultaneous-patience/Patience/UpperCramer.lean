module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Integral active systems and replacement-column bounds

These are the Cramer steps in §2; no extremality or active-system selection
is presumed by the linear algebra. -/
open scoped BigOperators Matrix
open Matrix

namespace Patience.Upper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplying a solution by the determinant produces the Cramer numerators,
even if the matrix is singular. -/
public theorem det_smul_of_mulVec {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) : A.det • x = A.cramer (A *ᵥ x) := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- The same integer determinant clears every coordinate of a real solution
with integral coefficient matrix and right-hand side. -/
public theorem integer_common_denominator
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℝ)
    (hx : (A.map (fun z : ℤ => (z : ℝ))) *ᵥ x = fun i => (b i : ℝ)) (i : ι) :
    (A.det : ℝ) * x i = ((A.cramer b i : ℤ) : ℝ) := by
  let M := A.map (fun z : ℤ => (z : ℝ))
  have c := congrFun (det_smul_of_mulVec M x) i
  rw [show M *ᵥ x = _ from hx, cramer_apply] at c
  change M.det * x i = _ at c
  rw [Int.cast_det, c, cramer_apply, Int.cast_det]
  congr 1
  ext u v
  by_cases h : v = i <;> simp [M, h]

/-- Once an integral nonsingular active system is selected, the reciprocal of
each strictly positive coordinate is at most the absolute determinant. -/
public theorem inv_le_abs_det_of_integer_system
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℝ)
    (hx : (A.map (fun z : ℤ => (z : ℝ))) *ᵥ x = fun i => (b i : ℝ))
    (hA : A.det ≠ 0) (i : ι) (hi : 0 < x i) :
    (x i)⁻¹ ≤ |(A.det : ℝ)| := by
  have h := congrArg abs (integer_common_denominator A b x hx i)
  rw [abs_mul, abs_of_pos hi] at h
  have hn : A.cramer b i ≠ 0 := by
    intro hbad
    have hd : (A.det : ℝ) ≠ 0 := by exact_mod_cast hA
    rw [hbad] at h
    simp only [Int.cast_zero, abs_zero] at h
    exact (mul_pos (abs_pos.mpr hd) hi).ne' h
  have hz : (1 : ℤ) ≤ |A.cramer b i| := by have := abs_pos.mpr hn; omega
  have hr : (1 : ℝ) ≤ |((A.cramer b i : ℤ) : ℝ)| := by exact_mod_cast hz
  apply (inv_le_iff_one_le_mul₀ hi).2
  rw [h]
  exact hr

/-- The retained coordinates are bounded by the total omitted mass times the
largest column-replacement determinant of the retained integer system. -/
public theorem retained_le_omitted_sum_mul {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℤ) (x : ι → ℝ) (c : κ → ι → ℝ) (y : κ → ℝ)
    (hA : A.det ≠ 0) (hy : ∀ j, 0 ≤ y j) (D : ℝ)
    (hx : (A.map (fun z : ℤ => (z : ℝ))) *ᵥ x = -(∑ j, y j • c j))
    (hD : ∀ i j, |((A.map (fun z : ℤ => (z : ℝ))).updateCol i (c j)).det| ≤ D)
    (i : ι) : x i ≤ (∑ j, y j) * D := by
  let M := A.map (fun z : ℤ => (z : ℝ))
  have hd : (1 : ℝ) ≤ |M.det| := by
    have h : (1 : ℤ) ≤ |A.det| := by have := abs_pos.mpr hA; omega
    rw [show M.det = (A.det : ℝ) from (Int.cast_det A).symm]
    exact_mod_cast h
  have hm : M.det * x i = -(∑ j, y j * (M.updateCol i (c j)).det) := by
    have h := congrFun (det_smul_of_mulVec M x) i
    rw [show M *ᵥ x = _ from hx, map_neg, map_sum] at h
    simpa [Finset.sum_apply, cramer_apply, map_smul] using h
  calc
    x i ≤ |x i| := le_abs_self _
    _ ≤ |M.det| * |x i| := le_mul_of_one_le_left (abs_nonneg _) hd
    _ = |∑ j, y j * (M.updateCol i (c j)).det| := by rw [← abs_mul, hm, abs_neg]
    _ ≤ ∑ j, |y j * (M.updateCol i (c j)).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, y j * D := by
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_of_nonneg (hy j)]
      exact mul_le_mul_of_nonneg_left (hD i j) (hy j)
    _ = _ := by rw [Finset.sum_mul]

end Patience.Upper
