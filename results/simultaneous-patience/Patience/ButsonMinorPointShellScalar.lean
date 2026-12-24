module
public import Patience.ButsonMinorPointActualRatio
public import Patience.ButsonMinorPointSourceShellCost

/-! # Harper §3 fixed-polylog quantitative shell scalar

A coarse logarithmic factor suffices above a fixed high polylog
height. These inequalities use the same source phase power and
true Ψ scale comparison; no conjectural pair bound is smuggled
in. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
open scoped Topology
noncomputable section

/-- Bound the literal sum of the two pair coefficients by a single
source-height power. This deliberately leaves the coarser log loss
sufficient for a high polylog minor cutoff. -/
theorem minorHarper_pair_coeff_le {r q : ℕ} {H L U α : ℝ}
    (hq : 0<q) (hr : 0<r) (hrq : r≤q)
    (hL : 1≤L) (hH : 1≤H) (hHQ : (q:ℝ)*L=2*H) (hHU : H≤U)
    (ha0 : 0≤α) (ha1 : α≤1) {w : ℝ} (hw0 : 0≤w) (hw : w≤1) :
    (r:ℝ)^(1-α)*(1+log (r:ℝ)) + U*(1/((q:ℝ)*L))^α*w ≤
      (U*H^(-α))*(3+2*log (q:ℝ)) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hrq' : (r:ℝ)≤q := by exact_mod_cast hrq
  have hqH : (q:ℝ)≤2*H := by rw [← hHQ]; exact le_mul_of_one_le_right hq0.le hL
  have hH0 := zero_lt_one.trans_le hH
  have hU : 0≤U := hH0.le.trans hHU
  have hlog := log_le_log hr0 hrq'
  have hrlog : 0≤log (r:ℝ) := log_nonneg hr1
  have h1 : (r:ℝ)^(1-α)≤(2*H)^(1-α) :=
    rpow_le_rpow hr0.le (hrq'.trans hqH) (sub_nonneg.mpr ha1)
  have h2 : (2*H)^(1-α)≤2*(U*H^(-α)) := by
    rw [mul_rpow (by norm_num) hH0.le, rpow_sub hH0,rpow_one,div_eq_mul_inv,← rpow_neg hH0.le]
    have hc : (2:ℝ)^(1-α)≤2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1-α≤1)).trans_eq (rpow_one _)
    exact mul_le_mul hc (mul_le_mul_of_nonneg_right hHU (by positivity)) (by positivity) (by norm_num)
  have h3 : U*(1/((q:ℝ)*L))^α*w≤U*H^(-α) := by
    have he : 1/((q:ℝ)*L)≤1/H := by
      rw [hHQ]
      exact one_div_le_one_div_of_le hH0 (by linarith)
    have he' := rpow_le_rpow (show 0≤1/((q:ℝ)*L) by positivity) he ha0
    have hneg : (1/H)^α=H^(-α) := by rw [one_div,inv_rpow hH0.le,← rpow_neg hH0.le]
    rw [hneg] at he'
    calc
      _ ≤ (U*H^(-α))*1 := mul_le_mul (mul_le_mul_of_nonneg_left he' hU) hw hw0 (by positivity)
      _ = _ := mul_one _
  have h4 : (r:ℝ)^(1-α)*(1+log (r:ℝ)) ≤
      (2*(U*H^(-α)))*(1+log (q:ℝ)) :=
    mul_le_mul (h1.trans h2) (by linarith) (by linarith) (by positivity)
  have hh := add_le_add h4 h3
  exact hh.trans_eq (by ring)

/-- Crude source-height comparison used below: q≤2H exactly,
so any log(q) is at most a fixed multiple of log X. -/
theorem minorHarper_height_log_le {X H : ℝ} {q : ℕ}
    (hX : 2≤X) (hq : 0<q) (hH : 2*H≤X) (hqH : (q:ℝ)≤2*H) :
    3+2*log (q:ℝ) ≤ (3/log 2+2)*log X := by
  have hℓ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hlog := log_le_log (show (0:ℝ)<q by exact_mod_cast hq) (hqH.trans hH)
  have hlog2 := log_le_log (by norm_num : (0:ℝ)<2) hX
  have h := mul_le_mul_of_nonneg_left hlog2 (show 0≤3/log (2:ℝ) by positivity)
  have he : (3/log (2:ℝ))*log 2=3 := by field_simp
  rw [he] at h
  nlinarith only [h,hlog]

/-- Final source shell exponent when α≥5/6. The original U is at
most 2H y², so U^(1−α) H^(−α/2) has a proved negative height power. -/
theorem minorHarper_shell_power_le {U H y α : ℝ}
    (hU1 : 1≤U) (hH1 : 1≤H) (hy1 : 1≤y)
    (hU : U≤2*H*y^2) (hα : (5:ℝ)/6≤α) :
    U^(1-α)*H^(-α/2)≤2*y^2*H^(-(1:ℝ)/4) := by
  have hU0 := zero_lt_one.trans_le hU1
  have hH0 := zero_lt_one.trans_le hH1
  have hy0 := zero_lt_one.trans_le hy1
  have h1 : U^(1-α)≤(2*H*y^2)^((1:ℝ)/6) :=
    (rpow_le_rpow_of_exponent_le hU1 (by linarith)).trans
      (rpow_le_rpow hU0.le hU (by norm_num))
  have h2 : H^(-α/2)≤H^(-(5:ℝ)/12) :=
    rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have h3 : (2:ℝ)^((1:ℝ)/6)≤2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one _)
  have h4 : (y^2)^((1:ℝ)/6)≤y^2 :=
    (rpow_le_rpow_of_exponent_le (one_le_pow₀ hy1) (by norm_num)).trans_eq (rpow_one _)
  calc
    _ ≤ (2*H*y^2)^((1:ℝ)/6)*H^(-(5:ℝ)/12) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2:ℝ)^((1:ℝ)/6)*(y^2)^((1:ℝ)/6)*H^(-(1:ℝ)/4) := by
      rw [mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) hH0.le]
      have he := (rpow_add hH0 ((1:ℝ)/6) (-(5:ℝ)/12)).symm
      have hexp : (1:ℝ)/6+(-(5:ℝ)/12)=-(1:ℝ)/4 := by norm_num
      rw [hexp] at he
      rw [← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (by positivity) (by norm_num)) (by positivity)

/-- Square-root balance of the actual Cauchy shell after putting the
two phase terms under one comparable-height coefficient. -/
theorem minorHarper_shell_sqrt_le {N Y U H y α A C M P : ℝ}
    (hN : 1≤N) (hY : 0≤Y) (hy : 1≤y) (hU : 1≤U) (hH : 1≤H)
    (hP : 0≤P) (hA : 0≤A) (hC : 0≤C) (_hM : 0≤M)
    (hα : (5:ℝ)/6≤α) (hU' : U≤2*H*y^2)
    (hcount : Y≤A*P*(1/U)^α)
    (hpair : M≤C*y*U*Y^2*H^(-α)*(log N)^2) :
    √(2*U*M)≤(2*√(2*C)*A)*P*y^3*log N*H^(-(1:ℝ)/4) := by
  have hlog := log_nonneg hN
  have hU0 := zero_lt_one.trans_le hU
  have hH0 := zero_lt_one.trans_le hH
  have hy0 := zero_lt_one.trans_le hy
  have hα0 : 0≤α := (by norm_num : (0:ℝ)≤5/6).trans hα
  let B := √(2*C)*√y*U*Y*H^(-α/2)*log N
  have hB : 0≤B := by dsimp [B]; positivity
  have h₁ : √(2*U*M)≤B := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hB,?_⟩
    have he : (H^(-α/2))^2=H^(-α) := by
      rw [← rpow_natCast,← rpow_mul hH0.le]
      norm_num
    have hS : B^2 = 2*U*(C*y*U*Y^2*H^(-α)*(log N)^2) := by
      dsimp [B]
      simp only [mul_pow,sq_sqrt (by positivity : 0≤2*C),sq_sqrt hy0.le,he]
      ring
    rw [hS]
    exact mul_le_mul_of_nonneg_left hpair (by positivity)
  refine h₁.trans ?_
  have hY' : Y≤A*P*U^(-α) := by
    simpa only [one_div,inv_rpow hU0.le,← rpow_neg hU0.le] using hcount
  have hsqrt : √y≤y := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hy0.le,?_⟩
    have hh := mul_nonneg (show 0≤y-1 by linarith) hy0.le
    nlinarith only [hh]
  have hp := minorHarper_shell_power_le hU hH hy hU' hα
  calc
    _ ≤ √(2*C)*√y*U*(A*P*U^(-α))*H^(-α/2)*log N := by
      dsimp [B]
      gcongr
    _ = (√(2*C)*A)*P*√y*log N*(U^(1-α)*H^(-α/2)) := by
      have he : U^(1-α)=U*U^(-α) := by
        rw [rpow_sub hU0,rpow_one,rpow_neg hU0.le,div_eq_mul_inv]
      rw [he]
      ring
    _ ≤ (√(2*C)*A)*P*y*log N*(2*y^2*H^(-(1:ℝ)/4)) := by gcongr
    _ = _ := by ring

end
end Patience.Sharp
