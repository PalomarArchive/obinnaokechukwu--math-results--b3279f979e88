module
public import Patience.PrimitiveLastVolumeLoss

/-! # Finite tail sums with the true number of unseen directions -/
open scoped BigOperators
namespace Patience.Primitive

public theorem last_binary_sum {h s t L : ℕ} (he : s+t+L=h) :
    (∑ j : Fin t, (1/2:ℝ)^(h-(s+j.val))) ≤ (1/2:ℝ)^L := by
  have H (a : ℕ) : (∑ j : Fin a, (1/2:ℝ)^(L+(a-j.val))) =
      (1/2:ℝ)^L - (1/2:ℝ)^(L+a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub,ih]
      rw [show L+(a+1)=L+a+1 by omega,pow_succ]
      ring
  have hu := H t
  have hpow (j : Fin t) : h-(s+j.val)=L+(t-j.val) := by omega
  simp only [hpow,hu]
  linarith [show 0≤(1/2:ℝ)^(L+t) by positivity]

public theorem last_wide_sum {h s t L : ℕ} (hh : 0<h) (he : s+t+L=h) :
    (∑ j : Fin L, ((h:ℝ)⁻¹)^(20*(h-(s+t+j.val)))) ≤ (L:ℝ)*((h:ℝ)⁻¹)^20 := by
  have hpos : (1:ℝ)≤h := by exact_mod_cast hh
  have hm : (h:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hpos
  calc
    _ ≤ ∑ _ : Fin L, ((h:ℝ)⁻¹)^20 := Finset.sum_le_sum (fun j _ =>
      pow_le_pow_of_le_one (by positivity) hm (by have H := j.isLt; omega))
    _ = _ := by simp

end Patience.Primitive
