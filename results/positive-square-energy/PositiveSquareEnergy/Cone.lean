module

public import PositiveSquareEnergy.Spectral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

@[expose] public section

/-!
# Distance to the positive semidefinite cone

For every Hermitian matrix, the minimum in `eq:cone` is attained by its negative
part. The attaining matrix and its positive semidefinite sum with the original
matrix are available together for the block restrictions in `eq:cost`.
-/

namespace PositiveSquareEnergy

open scoped ComplexOrder MatrixOrder
open Matrix Unitary

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Frobenius norm, summing over both axes of a rectangular block. -/
noncomputable def frobeniusSq (B : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖B i j‖ ^ 2

private theorem frobeniusSq_nonneg (B : Matrix m n ℂ) : 0 ≤ frobeniusSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- The ordered sum agrees with the square of Mathlib's Frobenius norm. -/
theorem frobeniusSq_eq_norm_sq (B : Matrix m n ℂ) : frobeniusSq B = ‖B‖ ^ 2 := by
  have he : ‖B‖ = Real.sqrt (frobeniusSq B) := by
    simp only [frobenius_norm_def, Real.rpow_two, Real.sqrt_eq_rpow, frobeniusSq]
  rw [he, Real.sq_sqrt (frobeniusSq_nonneg B)]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Taking the positive part retains exactly the strictly positive spectral summands. -/
theorem frobeniusSq_posPart (A : Matrix V V ℂ) (hA : A.IsHermitian) :
    frobeniusSq A⁺ = positiveEnergy A hA := by
  have hp := (CFC.posPart_nonneg A).posSemidef
  have he : ((A⁺) ^ 2).trace.re = ∑ i, (hA.eigenvalues i)⁺ ^ 2 := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc, hA.cfc_eq, Matrix.IsHermitian.cfc,
      ← map_pow, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self,
      one_mul, diagonal_pow, trace_diagonal]
    simp [← Complex.ofReal_pow]
  rw [frobeniusSq, ← trace_sq_eq_sum_norm_sq _ hp.isHermitian, he, positiveEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posPart_def]
  split
  · rename_i h
    rw [sup_eq_left.mpr h.le]
  · rename_i h
    rw [sup_eq_right.mpr (le_of_not_gt h), zero_pow (by decide : 2 ≠ 0)]

/-- The complex trace of a product of positive semidefinite matrices is real and nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {P Y : Matrix V V ℂ}
    (hP : P.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (P * Y).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [← Matrix.mul_assoc, trace_mul_cycle, star_eq_conjTranspose]
  exact (hP.mul_mul_conjTranspose_same B).trace_nonneg

private theorem frobeniusSq_add {P D : Matrix V V ℂ} (hP : P.IsHermitian) (hD : D.IsHermitian) :
    frobeniusSq (P + D) = frobeniusSq P + frobeniusSq D + 2 * (P * D).trace.re := by
  have he : ((P + D) ^ 2).trace = (P ^ 2).trace + (D ^ 2).trace + 2 * (P * D).trace := by
    simp only [pow_two, add_mul, mul_add, trace_add, trace_mul_comm D P]
    ring
  unfold frobeniusSq
  rw [← trace_sq_eq_sum_norm_sq _ (hP.add hD), ← trace_sq_eq_sum_norm_sq _ hP,
    ← trace_sq_eq_sum_norm_sq _ hD, he]
  simp

/-- The difference formula just before `eq:cone`. -/
theorem cone_difference (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    frobeniusSq (A + Y) - positiveEnergy A hA =
      frobeniusSq (Y - A⁻) + 2 * (A⁺ * Y).trace.re := by
  have hp := (CFC.posPart_nonneg A).posSemidef
  have hn := (CFC.negPart_nonneg A).posSemidef
  have he : A + Y = A⁺ + (Y - A⁻) := by
    calc
      _ = A⁺ - A⁻ + Y := by rw [CFC.posPart_sub_negPart A hA.isSelfAdjoint]
      _ = _ := by abel
  have ho : A⁺ * (Y - A⁻) = A⁺ * Y := by rw [mul_sub, CFC.posPart_mul_negPart, sub_zero]
  rw [he, frobeniusSq_add hp.isHermitian (hY.isHermitian.sub hn.isHermitian), ho,
    frobeniusSq_posPart A hA]
  ring

/-- Every positive semidefinite trial matrix gives an upper bound on positive energy. -/
theorem positiveEnergy_le_frobeniusSq_add (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    positiveEnergy A hA ≤ frobeniusSq (A + Y) := by
  rw [← sub_nonneg, cone_difference A hA Y hY]
  have ht := trace_mul_nonneg_of_posSemidef (CFC.posPart_nonneg A).posSemidef hY
  exact add_nonneg (frobeniusSq_nonneg _) (mul_nonneg zero_le_two (Complex.nonneg_iff.mp ht).1)

/-- An attaining trial matrix for which the sum is positive semidefinite and annihilates it. -/
theorem exists_cone_minimizer (A : Matrix V V ℂ) (hA : A.IsHermitian) :
    ∃ Y : Matrix V V ℂ, Y.PosSemidef ∧ (A + Y).PosSemidef ∧
      (A + Y) * Y = 0 ∧ frobeniusSq (A + Y) = positiveEnergy A hA := by
  have he : A + A⁻ = A⁺ := (sub_eq_iff_eq_add.mp (CFC.posPart_sub_negPart A hA.isSelfAdjoint)).symm
  refine ⟨A⁻, (CFC.negPart_nonneg A).posSemidef, ?_⟩
  rw [he]
  exact ⟨(CFC.posPart_nonneg A).posSemidef, CFC.posPart_mul_negPart A, frobeniusSq_posPart A hA⟩

/-- The minimum in `eq:cone` over the entire positive semidefinite cone. -/
theorem positiveEnergy_isLeast (A : Matrix V V ℂ) (hA : A.IsHermitian) :
    IsLeast {r : ℝ | ∃ Y : Matrix V V ℂ, Y.PosSemidef ∧ frobeniusSq (A + Y) = r}
      (positiveEnergy A hA) := by
  obtain ⟨Y, hY, _, _, he⟩ := exists_cone_minimizer A hA
  refine ⟨⟨Y, hY, he⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact positiveEnergy_le_frobeniusSq_add A hA B hB

end PositiveSquareEnergy
