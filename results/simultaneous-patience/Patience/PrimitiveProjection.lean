module
public import Patience.PrimitiveNorms
import Mathlib.Tactic.FieldSimp

/-! # The normalized Hadamard projection retains logarithmic volume (§4) -/

namespace Patience.Primitive

open Matrix

private theorem vec_square_sum_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    ∑ i, ((a • x) i)^2 = a^2 * ∑ i, (x i)^2 := by
  simp [mul_pow, Finset.mul_sum]

/-- If E has at most r unit changes in each row and column, the normalized projected
sign block loses at most 20r in log determinant. The input assumptions are entrywise
and orthogonality conditions, not assumptions of determinant or volume. -/
public theorem projected_volume_loss {h m : ℕ} (hh : 0 < h) (q r : ℝ) (hq : 1 ≤ q)
    (hr : 0 ≤ r) (small : 16*r^2 ≤ q^2*h)
    (H E : Matrix (Fin h) (Fin m) ℝ) (horth : Hᵀ*H = (h : ℝ) • 1)
    (hH : ∀ i j, |H i j| ≤ 1) (hE : ∀ i j, |E i j| ≤ 1)
    (rows : ∀ i, ∑ j, |E i j| ≤ r) (cols : ∀ j, ∑ i, |E i j| ≤ r) :
    let F := (-2/(q*h)) • (Hᵀ*E)
    (1+F).det ≠ 0 ∧ -20*r ≤ Real.log |(1+F).det| := by
  let a := -2/(q*h)
  let F := a • (Hᵀ*E)
  change (1+F).det ≠ 0 ∧ _
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hq' : 0 < q := by linarith
  have hden : 0 < q^2*h := by positivity
  have ha : a^2*h = 4/(q^2*h) := by dsimp [a]; field_simp; ring
  have haf : a^2*h*r^2 ≤ 1/4 := by
    rw [ha,div_mul_eq_mul_div,div_le_iff₀ hden]
    linarith
  have hA := hadamard_projection_le hh H horth
  have hop (v : Fin m → ℝ) : ∑ i, (F.mulVec v i)^2 ≤ (∑ i, (v i)^2)/4 := by
    have he : F *ᵥ v = a • (Hᵀ *ᵥ (E *ᵥ v)) := by rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
    rw [he, vec_square_sum_smul]
    calc
      _ ≤ a^2 * ((h : ℝ) * ∑ i, (E.mulVec v i)^2) :=
        mul_le_mul_of_nonneg_left (hA _) (sq_nonneg _)
      _ ≤ (a^2*h)*(r^2 * ∑ i, (v i)^2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sparse_operator_le E r hr rows cols v) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hdet,hlow⟩ := log_det_perturbed F hop
  have l1 : ∑ j, ∑ i, |E i j| ≤ (h : ℝ)*r := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rows i)
  have eE : energy E ≤ (h : ℝ)*r := by
    refine le_trans ?_ l1
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro i _
    rw [← sq_abs]; nlinarith [hE i j, abs_nonneg (E i j)]
  have eF : energy F ≤ a^2*h*energy E := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have he : (fun i => F i j) = a • (Hᵀ *ᵥ fun i => E i j) := rfl
    rw [show ∑ i, (F i j)^2 = a^2 * ∑ i, (Hᵀ.mulVec (fun k => E k j) i)^2 by
      simpa only [← he] using vec_square_sum_smul a (Hᵀ *ᵥ fun i => E i j)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA _) (sq_nonneg _)
  have hF : energy F ≤ 4*r := by
    refine eF.trans ?_
    calc
      _ ≤ a^2*h*((h : ℝ)*r) := mul_le_mul_of_nonneg_left eE (by positivity)
      _ = 4*r/q^2 := by rw [ha]; field_simp
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hq')).2 (by nlinarith [mul_nonneg hr (show 0 ≤ q^2-1 by nlinarith)])
  have trHE : |(Hᵀ*E).trace| ≤ (h : ℝ)*r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ l1)
    apply Finset.sum_le_sum; intro j _
    change |∑ i, H i j * E i j| ≤ ∑ i, |E i j|
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum; intro i _
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hH i j) (abs_nonneg (E i j))
  have htr : -2*r ≤ F.trace := by
    have hf : |F.trace| ≤ 2*r := by
      rw [show F.trace = a*(Hᵀ*E).trace from Matrix.trace_smul a _, abs_mul]
      calc
        _ ≤ |a| * ((h:ℝ)*r) := mul_le_mul_of_nonneg_left trHE (abs_nonneg _)
        _ = 2*r/q := by dsimp [a]; rw [abs_div,abs_of_pos (mul_pos hq' hh')]; norm_num; field_simp
        _ ≤ _ := (div_le_iff₀ hq').2 (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hq)])
    simpa only [neg_mul] using (abs_le.mp hf).1
  exact ⟨hdet, by linarith⟩

end Patience.Primitive
