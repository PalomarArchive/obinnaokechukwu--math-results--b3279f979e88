module
public import Patience.PrimitiveCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Size of the appended Bézout row (§4, unimodular completion)

We reduce integer coefficients modulo one nonzero cofactor, an integral form of the
rounding step. This avoids a choice of inner product and has the same entry bound. -/
namespace Patience.Primitive
open Matrix
open scoped BigOperators

/-- The signed maximal minors annihilate every original row. -/
public theorem sum_cofactor_mul_row {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (i : Fin h) : ∑ j, cofactor B j * B i j = 0 := by
  rw [← det_complete]
  apply Matrix.det_zero_of_row_eq (i_ne_j := Fin.castSucc_ne_last i)
  ext j
  simp

/-- Adding an integer combination of original rows to the last row leaves its determinant fixed. -/
public theorem det_complete_shift {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (w : Fin (h+1) → ℤ) (k : Fin h → ℤ) :
    (complete B (fun j => w j + ∑ i, k i * B i j)).det = (complete B w).det := by
  simp_rw [det_complete, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  suffices ∑ j, ∑ i, cofactor B j * (k i * B i j) = 0 by rw [this, add_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simpa only [Finset.mul_sum, mul_left_comm, mul_zero] using congrArg (k i * ·) (sum_cofactor_mul_row B i)

private theorem bounded_row {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ)
    (M : ℤ) (hB : ∀ i j, |B i j| ≤ M)
    (w : Fin (h+1) → ℤ) (hw : (complete B w).det = 1) :
    ∃ k : Fin h → ℤ, ∀ l, |w l + ∑ i, k i * B i l| ≤ 1 + h * M := by
  let A := complete B w
  have hA : A.det = 1 := hw
  have h_inv := Matrix.nonsing_inv_mul A (show IsUnit A.det by simp [hA])
  obtain ⟨j, hj⟩ : ∃ j, cofactor B j ≠ 0 := by
    by_contra! hn
    simp [det_complete, hn] at hw
  let d := cofactor B j
  have hd : d ≠ 0 := hj
  have hlast : A⁻¹ j (Fin.last h) = d := by
    rw [Matrix.inv_def, hA]; simp [A, d, adjugate_complete_last]
  let a (i : Fin h) := A⁻¹ j i.castSucc
  refine ⟨fun i => a i / d, fun l => ?_⟩
  have he := congrFun (congrFun h_inv j) l
  change (∑ i : Fin (h+1), A⁻¹ j i * A i l) = (1 : Matrix _ _ ℤ) j l at he
  rw [Fin.sum_univ_castSucc, hlast] at he
  simp only [A, complete_castSucc, complete_last] at he
  change (∑ i, a i * B i l) + d * w l = (1 : Matrix _ _ ℤ) j l at he
  have hsum : (∑ i, (a i % d) * B i l) + d * (∑ i, (a i / d) * B i l) =
      ∑ i, a i * B i l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (B i l) * (Int.emod_add_mul_ediv (a i) d)
  have hid : d * (w l + ∑ i, a i / d * B i l) =
      (1 : Matrix _ _ ℤ) j l - ∑ i, a i % d * B i l := by linarith [he, hsum, mul_add d (w l) (∑ i, a i / d * B i l)]
  have hentry : |(1 : Matrix (Fin (h+1)) (Fin (h+1)) ℤ) j l| ≤ 1 := by
    by_cases e : j = l <;> simp [Matrix.one_apply, e]
  have habs : |∑ i, a i % d * B i l| ≤ (h : ℤ) * (|d| * M) := by
    calc
      _ ≤ ∑ i, |a i % d * B i l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, |d| * M := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul, abs_of_nonneg (Int.emod_nonneg _ hd)]
        exact mul_le_mul (Int.emod_lt_abs _ hd).le (hB i l) (abs_nonneg _) (abs_nonneg _)
      _ = _ := by simp
  have h1 : (1 : ℤ) ≤ |d| := by have := abs_pos.mpr hd; omega
  have hp : |d| * |w l + ∑ i, a i / d * B i l| ≤ |d| * (1 + h*M) := by
    calc
      _ = |(1 : Matrix _ _ ℤ) j l - ∑ i, a i % d * B i l| := by rw [← abs_mul, hid]
      _ ≤ |(1 : Matrix _ _ ℤ) j l| + |∑ i, a i % d * B i l| := abs_sub _ _
      _ ≤ 1 + h * (|d| * M) := add_le_add hentry habs
      _ ≤ _ := by nlinarith
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr hd)).mp hp

/-- The input rectangular integer matrix itself is unchanged. The last row can be chosen with
every entry bounded by one plus the number of old rows times the input entry bound, and its
last inverse column still records every original cofactor. -/
public theorem exists_bounded_det_one_completion {h : ℕ}
    (B : Matrix (Fin h) (Fin (h+1)) ℤ) (M : ℤ)
    (hB : ∀ i j, |B i j| ≤ M) (hprim : Finset.univ.gcd (minor B) = 1) :
    ∃ w : Fin (h+1) → ℤ, (complete B w).det = 1 ∧ (∀ l, |w l| ≤ 1 + h*M) ∧
      ∀ j, (complete B w)⁻¹ j (Fin.last h) = cofactor B j := by
  obtain ⟨w, hw, _⟩ := exists_det_one_completion B hprim
  obtain ⟨k, hk⟩ := bounded_row B M hB w hw
  let w' := fun l => w l + ∑ i, k i * B i l
  have hw' : (complete B w').det = 1 := (det_complete_shift B w k).trans hw
  exact ⟨w', hw', hk, fun j => by simp [Matrix.inv_def, hw', adjugate_complete_last]⟩

end Patience.Primitive
