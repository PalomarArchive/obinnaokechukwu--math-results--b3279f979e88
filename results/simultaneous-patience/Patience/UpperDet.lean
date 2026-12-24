module
public import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The centered difference minor bound of §2 -/

open scoped BigOperators
open Matrix Module

namespace Patience.Upper

/-- Hadamard's column bound in real coordinates. -/
public theorem abs_det_le_col_lengths {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j, Real.sqrt (∑ i, A i j ^ 2) := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j)
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  have h := B.toBasis.orientation.abs_volumeForm_apply_le v
  rw [B.toBasis.orientation.volumeForm_robust B rfl, Basis.det_apply] at h
  have he : B.toBasis.toMatrix v = A := by ext i j; rfl
  rw [he] at h
  convert h using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [EuclideanSpace.norm_eq]
  simp [v, Real.norm_eq_abs, sq_abs]

/-- Real square bound for all minors of a common-reference difference array.
The first column in the augmented system is exactly one, and all other
columns are centered by the *same* reference; this saves a factor two per
column compared with independently bounding payoff differences. -/
public theorem abs_det_differences_le {b : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (G : Matrix (Fin (b+1)) (Fin b) ℝ) (hG : ∀ i j, G i j ∈ Set.Icc 0 q) :
    |(Matrix.of fun (i j : Fin b) => G i.succ j - G 0 j).det| ≤
      Real.sqrt (b+1) * ((q/2) * Real.sqrt (b+1)) ^ b := by
  let S : Matrix (Fin (b+1)) (Fin (b+1)) ℝ :=
    Matrix.of fun i => Fin.cons 1 (fun j => G i j - q/2)
  let T : Matrix (Fin (b+1)) (Fin (b+1)) ℝ :=
    Matrix.of fun i j => S i j + (if i = 0 then 0 else -1) * S 0 j
  have ht : T.det = S.det := Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i = 0 then 0 else -1) 0 (by simp) (by intros; rfl)
  have hminor : T.submatrix (0 : Fin (b+1)).succAbove Fin.succ =
      Matrix.of (fun (i j : Fin b) => G i.succ j - G 0 j) := by
    ext i j
    simp [T, S, submatrix_apply, Fin.succ_ne_zero]
  have hd : T.det = (Matrix.of fun (i j : Fin b) => G i.succ j - G 0 j).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hminor]
    simp [T, S, Fin.succ_ne_zero]
  rw [← hd, ht]
  refine (abs_det_le_col_lengths S).trans ?_
  rw [Fin.prod_univ_succ]
  have hzero : Real.sqrt (∑ i, S i 0 ^ 2) = Real.sqrt (b+1) := by simp [S]
  rw [hzero]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∏ _j : Fin b, ((q/2) * Real.sqrt (b+1)) := by
      apply Finset.prod_le_prod₀
      · intros; exact Real.sqrt_nonneg _
      · intro j _
        apply (Real.sqrt_le_left (by positivity)).mpr
        calc
          _ ≤ ∑ _i : Fin (b+1), (q/2)^2 := by
            apply Finset.sum_le_sum
            intro i _
            have hp := (hG i j).1
            have hq' := (hG i j).2
            simp [S]
            nlinarith [mul_nonneg hp (sub_nonneg.mpr hq')]
          _ = _ := by simp [Real.sq_sqrt (by positivity : (0:ℝ) ≤ b+1), mul_pow]; ring
    _ = _ := by simp

/-- Coefficient matrix for the normalization row (first row) and the selected
tight payoff rows. Its first column is the value variable. -/
@[expose] public def activeMatrix {R : Type*} [Ring R] {s : ℕ}
    (G : Matrix (Fin s) (Fin s) R) : Matrix (Fin (s+1)) (Fin (s+1)) R :=
  Matrix.of (Fin.cons (Fin.cons 0 (fun _ => 1))
    (fun i => Fin.cons (-1) (fun j => G i j)))

/-- The determinant of the active matrix obeys the exact bound H_q(s), without
assuming that the chosen payoff rows are independent. -/
public theorem abs_det_active_le {s : ℕ} (q : ℝ)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : ∀ i j, G i j ∈ Set.Icc 0 q) :
    |(activeMatrix G).det| ≤ Real.sqrt s * (Real.sqrt (1 + s * q^2/4)) ^ s := by
  let A := activeMatrix G
  let c : Fin (s+1) → ℝ := Fin.cons 0 (fun _ => q/2)
  let S : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := Matrix.of fun j i => A i j + c j * A i 0
  have hd : S.det = A.transpose.det := Matrix.det_eq_of_forall_row_eq_smul_add_const
    c 0 (by simp [c]) (by intros; rfl)
  rw [Matrix.det_transpose] at hd
  change |A.det| ≤ _
  rw [← hd]
  refine (abs_det_le_col_lengths S).trans ?_
  rw [Fin.prod_univ_succ]
  have hnorm : Real.sqrt (∑ i, S i 0 ^ 2) = Real.sqrt s := by
    rw [Fin.sum_univ_succ]
    simp [S, A, activeMatrix]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∏ _j : Fin s, Real.sqrt (1 + s * q^2/4) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
      intro j _
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_succ]
      calc
        _ ≤ 1 + ∑ _i : Fin s, (q/2)^2 := by
          apply add_le_add
          · simp [S, A, activeMatrix, c]
          · apply Finset.sum_le_sum; intro i _
            have hp := (hG j i).1
            have hh := (hG j i).2
            simp [S, A, activeMatrix, c]
            nlinarith [mul_nonneg hp (sub_nonneg.mpr hh)]
        _ = _ := by simp; ring
    _ = _ := by simp

end Patience.Upper
