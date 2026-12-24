module

public import Patience.TourShift
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Pinned Euler-tour matrix in adapted coordinates
The auxiliary swap-and-shear has unit determinant up to sign for every constant
block. The unknown coupling below the shift changes neither the determinant
nor the upper-left block of the inverse. -/

@[expose] public section
namespace Patience.Tour
open Matrix
noncomputable section
variable {R : Type*} [CommRing R] {s r : ℕ}

/-- Constant coordinates followed by pins. -/
def aux (W : Matrix (Fin r) (Fin r) R) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R := fromBlocks W 1 1 0

def auxInverse (W : Matrix (Fin r) (Fin r) R) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R := fromBlocks 0 1 1 (-W)

theorem aux_mul_inverse (W : Matrix (Fin r) (Fin r) R) :
    aux W * auxInverse W = 1 := by
  simp [aux, auxInverse, fromBlocks_multiply, fromBlocks_one]

theorem inverse_mul_aux (W : Matrix (Fin r) (Fin r) R) :
    auxInverse W * aux W = 1 := by
  simp [aux, auxInverse, fromBlocks_multiply, fromBlocks_one]

theorem aux_det_sq (W : Matrix (Fin r) (Fin r) R) : (aux W).det ^ 2 = 1 := by
  let Q := aux (0 : Matrix (Fin r) (Fin r) R)
  have hsq : Q * Q = 1 := by simp [Q, aux, fromBlocks_multiply, fromBlocks_one]
  have hdet : Q.det ^ 2 = 1 := by rw [pow_two, ← det_mul, hsq, det_one]
  let L : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R := fromBlocks (1 : Matrix (Fin r) (Fin r) R) W 0 1
  have hL : L.det = 1 := by simp [L, det_fromBlocks_zero₂₁]
  have h : aux W = L * Q := by simp [aux,L,Q,fromBlocks_multiply]
  rw [h, det_mul, hL, one_mul, hdet]

theorem shift_det (s : ℕ) (b : R) : (1 - band s b 1).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp
  · intro i j hij
    have hn : (i : ℕ) < (j : ℕ) := hij
    have h : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    have hne : i ≠ j := ne_of_lt hij
    simp [h, hne]

/-- The adapted-coordinate matrix; the bottom-left coupling is unrestricted. -/
def pinned (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin s) R)
    (W : Matrix (Fin r) (Fin r) R) :=
  fromBlocks (1 - band s b 1) 0 Z (aux W)

theorem pinned_det_sq (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin s) R)
    (W : Matrix (Fin r) (Fin r) R) : (pinned b Z W).det ^ 2 = 1 := by
  simp [pinned, det_fromBlocks_zero₁₂, shift_det, aux_det_sq]

/-- Explicit inverse of the full pinned matrix in these coordinates. -/
def pinnedInverse (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin s) R)
    (W : Matrix (Fin r) (Fin r) R) :=
  fromBlocks (resolvent s b) 0 (-(auxInverse W * Z * resolvent s b)) (auxInverse W)

theorem pinned_mul_inverse (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin s) R)
    (W : Matrix (Fin r) (Fin r) R) :
    pinned b Z W * pinnedInverse b Z W = 1 := by
  have hcancel : aux W * (auxInverse W * Z * resolvent s b) = Z * resolvent s b := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_mul_inverse, Matrix.one_mul]
  simp [pinned, pinnedInverse, fromBlocks_multiply, (shift_resolvent_twoSided s b).1,
    aux_mul_inverse, Matrix.mul_neg, hcancel, fromBlocks_one]

theorem pinned_inv_eq (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin s) R)
    (W : Matrix (Fin r) (Fin r) R) :
    (pinned b Z W)⁻¹ = pinnedInverse b Z W :=
  Matrix.inv_eq_right_inv (pinned_mul_inverse b Z W)

/-- Top subdiagonal coefficient survives the pins and constant coordinates. -/
theorem pinned_inverse_terminal (b : R) (Z : Matrix (Fin r ⊕ Fin r) (Fin (s+1)) R)
    (W : Matrix (Fin r) (Fin r) R) :
    (pinned b Z W)⁻¹ (Sum.inl (Fin.last s)) (Sum.inl 0) = b^s := by
  rw [pinned_inv_eq]
  exact resolvent_last_first s b

end
end Patience.Tour
