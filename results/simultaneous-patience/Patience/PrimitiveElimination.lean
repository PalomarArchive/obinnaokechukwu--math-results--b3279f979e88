module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Eliminating integer auxiliary equations (§4) -/

namespace Patience.Primitive

open Matrix

/-- If the auxiliary equations have a unit-determinant coefficient block and encode
the map W, they preserve the determinant and the old inverse as a leading submatrix. -/
public theorem auxiliary_elimination {n a : Type*} [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] (A E : Matrix n n ℤ) (U : Matrix n a ℤ)
    (C W : Matrix a n ℤ) (D : Matrix a a ℤ) (hd : D.det = 1)
    (hgate : D * W = -C) (hrep : E + U * W = A) (ha : A.det = 1) :
    (fromBlocks E U C D).det = 1 ∧
      (fromBlocks E U C D)⁻¹.submatrix Sum.inl Sum.inl = A⁻¹ := by
  classical
  let : Invertible D := D.invertibleOfIsUnitDet (by simp [hd])
  have hW : ⅟D * C = -W := by
    calc
      ⅟D * C = ⅟D * -(D * W) := by rw [hgate, neg_neg]
      _ = -W := by rw [Matrix.mul_neg, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  have hsch : E - U * ⅟D * C = A := by
    rwa [Matrix.mul_assoc, hW, Matrix.mul_neg, sub_neg_eq_add]
  have hdet : (fromBlocks E U C D).det = 1 := by
    rw [Matrix.det_fromBlocks₂₂, hd, hsch, ha, mul_one]
  refine ⟨hdet, ?_⟩
  let : Invertible (E - U * ⅟D * C) := Matrix.invertibleOfIsUnitDet _ (by rw [hsch, ha]; exact isUnit_one)
  let : Invertible (fromBlocks E U C D) := Matrix.invertibleOfIsUnitDet _ (by simp [hdet])
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  change ⅟(E - U * ⅟D * C) = A⁻¹
  rw [Matrix.invOf_eq_nonsing_inv, hsch]

end Patience.Primitive
