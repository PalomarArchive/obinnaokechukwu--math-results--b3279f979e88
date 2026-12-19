module

public import PositiveSquareEnergy.CopyIncrement

@[expose] public section

/-!
# Schur increments of disjoint blocks

Direct sums separate the two pentagons from the leaves in the sharpness
example of `prop:two`. A singleton column selects the diagonal inverse
entry and a block of r isolated vertices contributes r/t.
-/

namespace PositiveSquareEnergy

open Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [Fintype W] in
private theorem phaseMatrix_blockSum (A : Matrix V V ℂ) (B : Matrix W W ℂ) (t : ℝ) :
    phaseMatrix (fromBlocks A 0 0 B) t =
      fromBlocks (phaseMatrix A t) 0 0 (phaseMatrix B t) := by
  ext (i | i) (j | j) <;> simp [phaseMatrix, Matrix.one_apply]

theorem det_phaseMatrix_blockSum (A : Matrix V V ℂ) (B : Matrix W W ℂ) (t : ℝ) :
    (phaseMatrix (fromBlocks A 0 0 B) t).det =
      (phaseMatrix A t).det * (phaseMatrix B t).det := by
  rw [phaseMatrix_blockSum, det_fromBlocks_zero₂₁]

theorem rootIncrement_blockSum (A : Matrix V V ℂ) (hA : A.IsHermitian) (a : V → ℂ)
    (B : Matrix W W ℂ) (hB : B.IsHermitian) (b : W → ℂ) {t : ℝ} (ht : 0 < t) :
    rootIncrement (fromBlocks A 0 0 B) (Sum.elim a b) t =
      rootIncrement A a t + rootIncrement B b t := by
  have hi : (phaseMatrix (fromBlocks A 0 0 B) t)⁻¹ =
      fromBlocks (phaseMatrix A t)⁻¹ 0 0 (phaseMatrix B t)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have hu := isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero A hA ht)
    have hv := isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero B hB ht)
    rw [phaseMatrix_blockSum, fromBlocks_multiply]
    simp only [Matrix.mul_nonsing_inv _ hu, Matrix.mul_nonsing_inv _ hv,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
  have hs : star (Sum.elim a b) = Sum.elim (star a) (star b) := by
    funext j
    cases j <;> rfl
  rw [rootIncrement, hi, hs, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rfl

theorem rootIncrement_single_one (A : Matrix V V ℂ) (a : V) (t : ℝ) :
    rootIncrement A (Pi.single a 1) t = (phaseMatrix A t)⁻¹ a a := by
  have h : star (Pi.single a 1 : V → ℂ) = Pi.single a 1 := by
    funext i
    by_cases h : i = a <;> simp [h]
  rw [rootIncrement, h, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  rfl

theorem det_phaseMatrix_zero_fin (r : ℕ) (t : ℝ) :
    (phaseMatrix (0 : Matrix (Fin r) (Fin r) ℂ) t).det = (t : ℂ) ^ r := by
  simp [phaseMatrix]

theorem rootIncrement_zero_ones (r : ℕ) {t : ℝ} (ht : 0 < t) :
    rootIncrement (0 : Matrix (Fin r) (Fin r) ℂ) (fun _ => 1) t =
      (r : ℂ) / (t : ℂ) := by
  have hi : (phaseMatrix (0 : Matrix (Fin r) (Fin r) ℂ) t)⁻¹ =
      (t : ℂ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [phaseMatrix, smul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_smul]
  rw [rootIncrement, hi, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [dotProduct, div_eq_mul_inv]

end PositiveSquareEnergy
