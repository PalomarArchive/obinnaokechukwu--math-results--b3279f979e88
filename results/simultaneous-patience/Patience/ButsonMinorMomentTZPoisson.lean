module
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The real weight in Thorner–Zaman (4.6), with simple
nonoptimized small/large-argument bounds for their (4.7). -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- The actual weight in Thorner–Zaman equation (4.6). -/
def sourceTZPoissonWeight (j : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u)*u^j/(j.factorial:ℝ)

theorem source_tz_poisson_nonneg (j : ℕ) {u : ℝ} (hu : 0≤u) :
    0≤sourceTZPoissonWeight j u := by
  unfold sourceTZPoissonWeight
  positivity

theorem source_tz_poisson_le_one (j : ℕ) {u : ℝ} (hu : 0≤u) :
    sourceTZPoissonWeight j u ≤ 1 := by
  rw [sourceTZPoissonWeight,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp u hu j) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

private theorem source_tz_exp_weight_scaled (j : ℕ) {u a : ℝ}
    (hu : 0≤u) (ha : 0<a) :
    u^j/(j.factorial:ℝ) ≤ a⁻¹^j*Real.exp (a*u) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (a*u) (mul_nonneg ha.le hu) j) (pow_nonneg (inv_nonneg.mpr ha.le) j)
  refine le_of_eq_of_le ?_ h
  rw [mul_pow,← mul_div_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul]

/-- Small-argument tail with the original exponential factor intact. -/
theorem source_tz_poisson_small (j : ℕ) {u : ℝ} (hu : 0≤u)
    (huj : 256*u≤j) :
    sourceTZPoissonWeight j u ≤ Real.exp (-u)*(1/64:ℝ)^j := by
  rw [sourceTZPoissonWeight,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left
    ((source_tz_exp_weight_scaled j hu (by norm_num : (0:ℝ)<256)).trans ?_) (by positivity)
  calc
    _ ≤ (256:ℝ)⁻¹^j*Real.exp j :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huj) (by positivity)
    _ = ((256:ℝ)⁻¹*Real.exp 1)^j := by rw [mul_pow,← Real.exp_natCast_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_one_lt_three]) _

/-- Large-argument tail saves half the original exponential factor. -/
theorem source_tz_poisson_large (j : ℕ) {u : ℝ} (hu : 0≤u)
    (huj : 32*(j:ℝ)≤u) :
    sourceTZPoissonWeight j u ≤ Real.exp (-(u/2))*(1/64:ℝ)^j := by
  have hex : Real.exp (-8)≤(1/256:ℝ) := by
    rw [Real.exp_neg]
    have hh := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 8
    rw [← Real.exp_natCast_mul,mul_one] at hh
    norm_num at hh
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<256) hh
  have h := source_tz_exp_weight_scaled j hu (by norm_num : (0:ℝ)<1/4)
  rw [sourceTZPoissonWeight,mul_div_assoc]
  calc
    _ ≤ Real.exp (-u)*((1/4:ℝ)⁻¹^j*Real.exp ((1/4:ℝ)*u)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp (-(u/2))*((1/4:ℝ)⁻¹^j*Real.exp (-(u/4))) := by
      rw [mul_left_comm,mul_left_comm (Real.exp (-(u/2))),← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(u/2))*((1/4:ℝ)⁻¹^j*Real.exp ((j:ℝ)*(-8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (by positivity)) (by positivity)
    _ = Real.exp (-(u/2))*(((1/4:ℝ)⁻¹ * Real.exp (-8))^j) := by
      rw [Real.exp_natCast_mul,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- Exponential tilting bound, used on the composite prime powers. -/
theorem source_tz_poisson_exp_tilt (j : ℕ) {u a : ℝ} (hu : 0≤u) (ha : 0<a) :
    sourceTZPoissonWeight j u ≤ Real.exp ((a-1)*u)*a⁻¹^j := by
  have h := source_tz_exp_weight_scaled j hu ha
  rw [sourceTZPoissonWeight,mul_div_assoc]
  calc
    _ ≤ Real.exp (-u)*(a⁻¹^j*Real.exp (a*u)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.exp_add,show -u+a*u=(a-1)*u by ring,mul_comm]

end
end Patience.Sharp
end
