module

public import Patience.TourPinned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Passing from group coordinates to shift coordinates
A synthesis matrix stores the zero-sum directions and group indicators. Its dual
reads their coefficients. The multiplication below transports the pinned
resolvent without imposing any assumptions on the entries of the inverse.
-/

@[expose] public section
namespace Patience.Tour
open Matrix
noncomputable section
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] {s r : ℕ}

/-- A complete system of main-coordinate directions and constant vectors,
with its coordinate maps. The equations are the two block expansions of the
change of basis and its inverse. -/
structure Frame (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] (s r : ℕ) where
  U : Matrix I (Fin s) R
  E : Matrix I (Fin r) R
  V : Matrix (Fin s) I R
  L : Matrix (Fin r) I R
  vu : V * U = 1
  ve : V * E = 0
  lu : L * U = 0
  le : L * E = 1
  synth : U * V + E * L = 1

namespace Frame
variable (H : Frame R I s r)

/-- Synthesis on the extended coordinate system (directions, constants, pins). -/
def P : Matrix (I ⊕ Fin r) (Fin s ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks H.U (fromCols H.E 0) 0 (fromCols 0 1)

/-- Dual coordinate map on the same extension. -/
def Q : Matrix (Fin s ⊕ (Fin r ⊕ Fin r)) (I ⊕ Fin r) R :=
  fromBlocks H.V 0 (fromRows H.L 0) (fromRows 0 1)

theorem PQ : H.P * H.Q = 1 := by
  simp [P,Q,fromBlocks_multiply,fromCols_mul_fromRows,H.synth,fromBlocks_one]

theorem QP : H.Q * H.P = 1 := by
  simp [P,Q,fromBlocks_multiply,fromRows_mul,mul_fromCols,H.vu,H.ve,H.lu,H.le]
  rw [← fromBlocks_one]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [fromRows,fromCols,Matrix.one_apply, Sum.elim]

/-- Physical main block: identity, a zero-sum shift and a correction acting
only on group constants. In physical coordinates the two rank-one terms of
each transition are precisely the sign transfer block. -/
def main (b : R) (W : Matrix (Fin r) (Fin r) R) : Matrix I I R :=
  1 - H.U * band s b 1 * H.V + H.E * (W - 1) * H.L

theorem main_mul_U (b : R) (W : Matrix (Fin r) (Fin r) R) :
    H.main b W * H.U = H.U * (1 - band s b 1) := by
  simp [main,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,H.vu,H.lu,Matrix.mul_sub]

theorem main_mul_E (b : R) (W : Matrix (Fin r) (Fin r) R) :
    H.main b W * H.E = H.E * W := by
  simp [main,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,H.ve,H.le,Matrix.mul_sub]

/-- Add the physical pins: read via `F`, copy via the constant vectors. -/
def phys (b : R) (W : Matrix (Fin r) (Fin r) R) (F : Matrix (Fin r) I R) :=
  fromBlocks (H.main b W) H.E F 0

def coupling (F : Matrix (Fin r) I R) : Matrix (Fin r ⊕ Fin r) (Fin s) R :=
  fromRows 0 (F * H.U)

theorem phys_mul_P (b : R) (W : Matrix (Fin r) (Fin r) R)
    (F : Matrix (Fin r) I R) (hF : F * H.E = 1) :
    H.phys b W F * H.P = H.P * pinned b (H.coupling F) W := by
  simp [phys,P,pinned,coupling,aux,fromBlocks_multiply,fromCols_mul_fromRows,
    fromCols_mul_fromBlocks,mul_fromCols,H.main_mul_U,H.main_mul_E,hF]
  ext i j
  cases j <;> simp [fromCols]

theorem phys_inverse (b : R) (W : Matrix (Fin r) (Fin r) R)
    (F : Matrix (Fin r) I R) (hF : F * H.E = 1) :
    (H.phys b W F)⁻¹ = H.P * pinnedInverse b (H.coupling F) W * H.Q := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.phys_mul_P b W F hF,
    Matrix.mul_assoc H.P, pinned_mul_inverse, Matrix.mul_one, H.PQ]

theorem phys_inverse_coordinates (b : R) (W : Matrix (Fin r) (Fin r) R)
    (F : Matrix (Fin r) I R) (hF : F * H.E = 1) :
    H.Q * (H.phys b W F)⁻¹ * H.P = pinnedInverse b (H.coupling F) W := by
  rw [H.phys_inverse b W F hF, ← Matrix.mul_assoc H.Q, ← Matrix.mul_assoc H.Q,
    H.QP, Matrix.one_mul, Matrix.mul_assoc, H.QP, Matrix.mul_one]

/-- The physical determinant also has square one; the index types need not be
definitionally the same. Sylvester's rectangular determinant identity allows
us to avoid a gratuitous choice of an enumeration of the physical coordinates. -/
theorem phys_det_sq (b : R) (W : Matrix (Fin r) (Fin r) R)
    (F : Matrix (Fin r) I R) (hF : F * H.E = 1) :
    (H.phys b W F).det ^ 2 = 1 := by
  let M := pinned b (H.coupling F) W
  have hleft : 1 + H.P * ((M-1) * H.Q) = H.phys b W F := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, H.PQ,
      ← H.phys_mul_P b W F hF, Matrix.mul_assoc, H.PQ, Matrix.mul_one]
    simp
  have hright : 1 + ((M-1) * H.Q) * H.P = M := by
    rw [Matrix.mul_assoc, H.QP, Matrix.mul_one]
    simp
  have he := Matrix.det_one_add_mul_comm H.P ((M-1) * H.Q)
  rw [hleft, hright] at he
  rw [he]
  exact pinned_det_sq b _ W

end Frame
end
end Patience.Tour
