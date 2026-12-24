module

public import Patience.TourBasis
public import Mathlib.Basic.Real.Basic

/-! # The block Hadamard coordinate frame
The normalized transpose provides the dual of each group Hadamard matrix.
A permutation of the columns gives the tour order; the remaining columns
span the constants. No invertibility or inverse estimate for the game matrix
is assumed. -/

@[expose] public section
namespace Patience.Tour
open Matrix
noncomputable section
variable {s r : ℕ}

/-- Partition a pair of mutually inverse basis matrices into the directions and constants. -/
def splitFrame {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (D : Matrix I (Fin s ⊕ Fin r) R) (B : Matrix (Fin s ⊕ Fin r) I R)
    (hBD : B * D = 1) (hDB : D * B = 1) : Frame R I s r where
  U := D.submatrix id Sum.inl
  E := D.submatrix id Sum.inr
  V := B.submatrix Sum.inl id
  L := B.submatrix Sum.inr id
  vu := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hBD]
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  ve := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hBD]
    ext i j; simp [Matrix.submatrix_apply]
  lu := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hBD]
    ext i j; simp [Matrix.submatrix_apply]
  le := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hBD]
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  synth := by
    ext i j
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_sum_type]
      using congrArg (fun A : Matrix I I R => A i j) hDB

/-- Each group gets a copy of the sign-column matrix. Physical indices are
(within-group coordinate, group). -/
def groupBasis (H : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) ℝ := blockDiagonal (fun _ => H)

def groupDual (H : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r × Fin r) (Fin r × Fin r) ℝ :=
  blockDiagonal (fun _ => (r : ℝ)⁻¹ • Hᵀ)

theorem group_dual_left (H : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r)
    (h : Hᵀ * H = (r : ℝ) • 1) : groupDual H * groupBasis H = 1 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  simp only [groupBasis, groupDual, ← blockDiagonal_mul, Matrix.smul_mul, h, smul_smul,
    inv_mul_cancel₀ hr', one_smul]
  exact Matrix.blockDiagonal_one

/-- Relabel the nonconstant columns by the tour and group constants separately. -/
def hadamardFrame (H : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r)
    (h : Hᵀ * H = (r : ℝ) • 1) (lab : (Fin s ⊕ Fin r) ≃ (Fin r × Fin r)) :
    Frame ℝ (Fin r × Fin r) s r :=
  splitFrame ((groupBasis H).submatrix id lab) ((groupDual H).submatrix lab id)
    (by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, group_dual_left H hr h,
        submatrix_one_equiv])
    (by
      rw [submatrix_mul_equiv, mul_eq_one_comm.mp (group_dual_left H hr h), submatrix_id_id])

/-- Read the first coordinate in each group. -/
def groupRead (first : Fin r) : Matrix (Fin r) (Fin r × Fin r) ℝ :=
  Matrix.of fun g p => if p = (first,g) then 1 else 0

theorem read_mul (first : Fin r) {J : Type*} (A : Matrix (Fin r × Fin r) J ℝ) (g : Fin r) (j : J) :
    (groupRead first * A) g j = A (first,g) j := by
  classical
  simp [groupRead, Matrix.mul_apply, ite_mul]

theorem read_constant (H : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r)
    (h : Hᵀ * H = (r : ℝ) • 1) (lab : (Fin s ⊕ Fin r) ≃ (Fin r × Fin r))
    (first : Fin r) (hc : ∀ i, H i first = 1)
    (hlab : ∀ g, lab (Sum.inr g) = (first,g)) :
    groupRead first * (hadamardFrame H hr h lab).E = 1 := by
  ext g j
  rw [read_mul]
  change groupBasis H (first,g) (lab (Sum.inr j)) = _
  simp [groupBasis,hlab,Matrix.one_apply,blockDiagonal_apply,hc]

end
end Patience.Tour
