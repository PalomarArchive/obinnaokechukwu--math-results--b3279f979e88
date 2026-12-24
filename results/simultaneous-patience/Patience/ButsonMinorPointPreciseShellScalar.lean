module
public import Patience.ButsonMinorPointShellScalar

/-! # Harper's separate two phase scalar balances
The off-zero piece cancels its extra sqrt(y) against the negative
power of the shell U. The zero piece uses the actual prime weight
sum. Keeping them separate makes the final harmless log exponent
independent of κ. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
open scoped Topology
noncomputable section

/-- The exact height exponent for the nonzero paired residue shell. -/
theorem minorHarper_off_shell_power_le {U H y α : ℝ}
    (hH : 1≤H) (hy : 1≤y) (hU : H*y≤U) (ha : (5:ℝ)/6≤α) (_ha1 : α≤1) :
    U^((1:ℝ)/2-α)*y^((1:ℝ)/2)*H^((1-α)/2) ≤ y^(1-α)*H^(-(1:ℝ)/4) := by
  have hH0 := zero_lt_one.trans_le hH
  have hy0 := zero_lt_one.trans_le hy
  have h₁ := rpow_le_rpow_of_nonpos (mul_pos hH0 hy0) hU
    (show (1:ℝ)/2-α≤0 by linarith)
  calc
    _ ≤ (H*y)^((1:ℝ)/2-α)*y^((1:ℝ)/2)*H^((1-α)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)
    _ = y^(1-α)*H^(1-3*α/2) := by
      rw [mul_rpow hH0.le hy0.le]
      have he : y^((1:ℝ)/2-α)*y^((1:ℝ)/2)=y^(1-α) := by rw [← rpow_add hy0]; congr 1; ring
      have he' : H^((1:ℝ)/2-α)*H^((1-α)/2)=H^(1-3*α/2) := by rw [← rpow_add hH0]; congr 1; ring
      rw [← he,← he']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hH (by linarith)) (by positivity)

/-- The exact height exponent for the zero paired residue shell. -/
theorem minorHarper_zero_shell_power_le {U H y α : ℝ}
    (hH : 1≤H) (hy : 1≤y) (hU0 : 0≤U) (hU : U≤2*H*y^2)
    (ha : (5:ℝ)/6≤α) (ha1 : α≤1) :
    U^(1-α)*H^(-α/2) ≤ 2*(y^(1-α))^2*H^(-(1:ℝ)/4) := by
  have hH0 := zero_lt_one.trans_le hH
  have hy0 := zero_lt_one.trans_le hy
  have h₁ := rpow_le_rpow hU0 hU (sub_nonneg.mpr ha1)
  calc
    _ ≤ (2*H*y^2)^(1-α)*H^(-α/2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (2:ℝ)^(1-α)*(y^(1-α))^2*H^(1-3*α/2) := by
      rw [mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) hH0.le]
      have hy' : (y^2)^(1-α)=(y^(1-α))^2 := by
        rw [← rpow_natCast y 2,← rpow_natCast (y^(1-α)) 2,
          ← rpow_mul hy0.le,← rpow_mul hy0.le,mul_comm]
      have he : H^(1-α)*H^(-α/2)=H^(1-3*α/2) := by rw [← rpow_add hH0]; congr 1; ring
      rw [hy',← he]
      ring
    _ ≤ _ := by
      have h₂ : (2:ℝ)^(1-α)≤2 :=
        (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (rpow_one _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₂ (by positivity))
        (rpow_le_rpow_of_exponent_le hH (by linarith)) (by positivity) (by positivity)

/-- S₁ square-root scale after the true right count comparison. -/
theorem minorHarper_off_shell_sqrt_le {N Y U H y α A C M P D : ℝ}
    (hN : 1≤N) (hY : 0≤Y) (hy : 1≤y) (hH : 1≤H) (hU : H*y≤U)
    (hP : 0≤P) (hA : 0≤A) (hC : 0≤C) (_hD : 0≤D) (hα : (5:ℝ)/6≤α) (hα1 : α≤1)
    (hcount : Y≤A*P*(1/U)^α) (hyα : y^(1-α)≤D*log N)
    (hpair : M≤C*y*Y^2*H^(1-α)*(log N)^2) :
    √(2*U*M)≤(√(2*C)*A*D)*P*(log N)^2*H^(-(1:ℝ)/4) := by
  have hlog := log_nonneg hN
  have hH0 := zero_lt_one.trans_le hH
  have hy0 := zero_lt_one.trans_le hy
  have hU0 := (mul_pos hH0 hy0).trans_le hU
  let B := √(2*C)*U^((1:ℝ)/2)*Y*y^((1:ℝ)/2)*H^((1-α)/2)*log N
  have hB : 0≤B := by dsimp [B]; positivity
  have h₁ : √(2*U*M)≤B := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hB,?_⟩
    have hp (x s : ℝ) (hx : 0≤x) : (x^(s/2))^2=x^s := by
      rw [← rpow_natCast,← rpow_mul hx]
      norm_num
    have he : B^2 = 2*U*(C*y*Y^2*H^(1-α)*(log N)^2) := by
      dsimp [B]
      have hU' : (U^((1:ℝ)/2))^2=U := (hp U 1 hU0.le).trans (rpow_one _)
      have hy' : (y^((1:ℝ)/2))^2=y := (hp y 1 hy0.le).trans (rpow_one _)
      simp only [mul_pow,sq_sqrt (by positivity : 0≤2*C),hU',hy',hp H (1-α) hH0.le]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hpair (by positivity)
  refine h₁.trans ?_
  have hY' : Y≤A*P*U^(-α) := by
    simpa only [one_div,inv_rpow hU0.le,← rpow_neg hU0.le] using hcount
  have hp := minorHarper_off_shell_power_le hH hy hU hα hα1
  calc
    _ ≤ √(2*C)*U^((1:ℝ)/2)*(A*P*U^(-α))*y^((1:ℝ)/2)*H^((1-α)/2)*log N := by
      dsimp [B]
      gcongr
    _ = (√(2*C)*A)*P*log N*(U^((1:ℝ)/2-α)*y^((1:ℝ)/2)*H^((1-α)/2)) := by
      rw [rpow_sub hU0,div_eq_mul_inv,rpow_neg hU0.le]
      ring
    _ ≤ (√(2*C)*A)*P*log N*((D*log N)*H^(-(1:ℝ)/4)) := by
      exact mul_le_mul_of_nonneg_left (hp.trans
        (mul_le_mul_of_nonneg_right hyα (by positivity))) (by positivity)
    _ = _ := by ring

/-- S₂ square-root scale after the true right count comparison. -/
theorem minorHarper_zero_shell_sqrt_le {N Y U H y α A C M P D : ℝ}
    (hN : 1≤N) (hY : 0≤Y) (hy : 1≤y) (hU : 1≤U) (hH : 1≤H)
    (hP : 0≤P) (hA : 0≤A) (hC : 0≤C) (_hD : 0≤D)
    (hα : (5:ℝ)/6≤α) (hα1 : α≤1) (hU' : U≤2*H*y^2)
    (hcount : Y≤A*P*(1/U)^α) (hyα : y^(1-α)≤D*log N)
    (hpair : M≤C*U*Y^2*H^(-α)*(log N)^2) :
    √(2*U*M)≤(2*√(2*C)*A*D^2)*P*(log N)^3*H^(-(1:ℝ)/4) := by
  have hlog := log_nonneg hN
  have hU0 := zero_lt_one.trans_le hU
  have hH0 := zero_lt_one.trans_le hH
  let B := √(2*C)*U*Y*H^(-α/2)*log N
  have hB : 0≤B := by dsimp [B]; positivity
  have h₁ : √(2*U*M)≤B := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hB,?_⟩
    have he : (H^(-α/2))^2=H^(-α) := by
      rw [← rpow_natCast,← rpow_mul hH0.le]
      norm_num
    have hS : B^2 = 2*U*(C*U*Y^2*H^(-α)*(log N)^2) := by
      dsimp [B]
      simp only [mul_pow,sq_sqrt (by positivity : 0≤2*C),he]
      ring
    rw [hS]
    exact mul_le_mul_of_nonneg_left hpair (by positivity)
  refine h₁.trans ?_
  have hY' : Y≤A*P*U^(-α) := by
    simpa only [one_div,inv_rpow hU0.le,← rpow_neg hU0.le] using hcount
  have hp := minorHarper_zero_shell_power_le hH hy hU0.le hU' hα hα1
  calc
    _ ≤ √(2*C)*U*(A*P*U^(-α))*H^(-α/2)*log N := by
      dsimp [B]
      gcongr
    _ = (√(2*C)*A)*P*log N*(U^(1-α)*H^(-α/2)) := by
      rw [rpow_sub hU0,rpow_one,div_eq_mul_inv,rpow_neg hU0.le]
      ring
    _ ≤ (√(2*C)*A)*P*log N*(2*(D*log N)^2*H^(-(1:ℝ)/4)) := by
      have hs : (y^(1-α))^2≤(D*log N)^2 := pow_le_pow_left₀ (by positivity) hyα 2
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
        (show 0≤H^(-(1:ℝ)/4) by positivity)
      exact mul_le_mul_of_nonneg_left (hp.trans hb) (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
