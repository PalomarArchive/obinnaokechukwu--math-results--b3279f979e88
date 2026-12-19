module

public import PositiveSquareEnergy.Resolvent
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Eliminating a block at one root

In `eq:schur` the two off-diagonal blocks of the phase matrix both carry
a factor i. The Schur complement therefore adds the quadratic form to the
root diagonal, leaving all other exterior entries unchanged.
-/

namespace PositiveSquareEnergy

open Matrix
open Complex (I)

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Type*} [Fintype U] [DecidableEq U]

/-- The only coupling to the exterior is the column b at root r. -/
def rootColumn (r : U) (b : V → ℂ) : Matrix V U ℂ :=
  Matrix.of fun i j => if r = j then b i else 0

omit [Fintype U] [DecidableEq V] in
private theorem rootColumn_product (r : U) (b : V → ℂ) (D : Matrix V V ℂ) :
    (rootColumn r b)ᴴ * D * rootColumn r b = single r r (star b ⬝ᵥ (D *ᵥ b)) := by
  rw [Matrix.mul_assoc]
  ext i j
  by_cases hi : r = i
  · by_cases hj : r = j
    · subst i
      subst j
      rw [Matrix.single_apply_same]
      simp [Matrix.mul_apply, rootColumn, dotProduct, Matrix.mulVec]
    · simp [Matrix.mul_apply, rootColumn, hj]
  · simp [Matrix.mul_apply, rootColumn, hi]

/-- The Schur determinant formula with an arbitrary exterior block. -/
theorem det_schur_root (A : Matrix U U ℂ) (r : U) (C : Matrix V V ℂ)
    (hC : C.IsHermitian) (b : V → ℂ) {t : ℝ} (ht : 0 < t) :
    (fromBlocks A (I • (rootColumn r b)ᴴ) (I • rootColumn r b) (phaseMatrix C t)).det =
      (phaseMatrix C t).det * (A + single r r (rootIncrement C b t)).det := by
  let := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero C hC ht))
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    rootColumn_product, rootIncrement]

/-- Factor the determinant of the full phase matrix by eliminating the interior C. -/
theorem det_phaseMatrix_fromBlocks_root (A : Matrix U U ℂ) (r : U) (C : Matrix V V ℂ)
    (hC : C.IsHermitian) (b : V → ℂ) {t : ℝ} (ht : 0 < t) :
    (phaseMatrix (fromBlocks A (rootColumn r b)ᴴ (rootColumn r b) C) t).det =
      (phaseMatrix C t).det *
        (phaseMatrix A t + single r r (rootIncrement C b t)).det := by
  have he : phaseMatrix (fromBlocks A (rootColumn r b)ᴴ (rootColumn r b) C) t =
      fromBlocks (phaseMatrix A t) (I • (rootColumn r b)ᴴ) (I • rootColumn r b) (phaseMatrix C t) := by
    ext (i | i) (j | j) <;> simp [phaseMatrix, Matrix.one_apply]
  rw [he, det_schur_root _ _ _ hC _ ht]

end PositiveSquareEnergy
