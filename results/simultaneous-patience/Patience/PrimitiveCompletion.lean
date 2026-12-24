module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Completing a primitive rectangular matrix (§4) -/

namespace Patience.Primitive

open Matrix
open scoped BigOperators

/-- Maximal minor indexed by its deleted column (before applying a Laplace sign). -/
@[expose] public def minor {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (j : Fin (h+1)) : ℤ :=
  (B.submatrix id j.succAbove).det

/-- The cofactor column for a row appended below the rectangular matrix. -/
public def cofactor {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (j : Fin (h+1)) : ℤ :=
  (-1 : ℤ) ^ (h + j.val) * minor B j

/-- In particular the bottom right cofactor is the determinant of the first h columns. -/
public theorem cofactor_last {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) :
    cofactor B (Fin.last h) = (B.submatrix id Fin.castSucc).det := by
  simp [cofactor, minor, ← two_mul, pow_mul]

/-- Append a last row without changing the given first rows. -/
public def complete {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (w : Fin (h+1) → ℤ) :
    Matrix (Fin (h+1)) (Fin (h+1)) ℤ := Matrix.of fun i j => if hi : i.val < h then B ⟨i.val, hi⟩ j else w j

@[simp] public theorem complete_castSucc {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) (i : Fin h) (j : Fin (h+1)) :
    complete B w i.castSucc j = B i j := by simp [complete]

@[simp] public theorem complete_last {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) (j : Fin (h+1)) :
    complete B w (Fin.last h) j = w j := by simp [complete]

private theorem deletedLast {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) (j : Fin (h+1)) :
    (complete B w).submatrix (Fin.last h).succAbove j.succAbove = B.submatrix id j.succAbove := by
  ext i k
  simp [Matrix.submatrix_apply]

/-- The determinant as a linear functional of the last row, with the actual signed minors. -/
public theorem det_complete {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) :
    (complete B w).det = ∑ j, cofactor B j * w j := by
  rw [Matrix.det_succ_row (complete B w) (Fin.last h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [deletedLast]; simp [cofactor, minor, mul_right_comm]

/-- The signed minor is independent of the row chosen to complete the matrix. -/
public theorem adjugate_complete_last {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) (j : Fin (h+1)) :
    (complete B w).adjugate j (Fin.last h) = cofactor B j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, deletedLast]
  rfl

/-- A rectangular integer matrix whose maximal minors have gcd one has a determinant-one
completion. Its last inverse column is precisely the signed-minor vector. -/
public theorem exists_det_one_completion {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (hprim : Finset.univ.gcd (minor B) = 1) :
    ∃ w : Fin (h+1) → ℤ, (complete B w).det = 1 ∧
      ∀ j, (complete B w)⁻¹ j (Fin.last h) = cofactor B j := by
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ (minor B)
  let w (j : Fin (h+1)) := (-1 : ℤ) ^ (h+j.val) * g j
  have hdet : (complete B w).det = 1 := by
    rw [det_complete, ← hprim, hg]
    apply Finset.sum_congr rfl
    intro j _
    have hsq : ((-1 : ℤ) ^ (h+j.val))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    dsimp [cofactor,w]
    linear_combination (minor B j * g j) * hsq
  refine ⟨w, hdet, fun j => ?_⟩
  simp [Matrix.inv_def, hdet, adjugate_complete_last]

end Patience.Primitive
