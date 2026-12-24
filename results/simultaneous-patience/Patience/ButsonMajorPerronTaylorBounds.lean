module
public import Patience.ButsonMajorPerronCumulants

/-! # Uniform coefficient bounds for the published Perron Taylor argument -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Uniform fourth-derivative bound on the whole vertical line with
fixed real part a≥b>0, at the exact source scale σ₂(log y)². -/
theorem smoothPerronLogFourth_vertical_bound {a b y : ℝ} (hb : 0<b) (hba : b≤a)
    (τ : ℝ) :
    ‖smoothPerronLogFourth y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤
      (6/(1-(2:ℝ)^(-b))^2)*(log y)^2*smoothPerronRealVariance y a := by
  let z : ℂ := (a:ℂ)+(τ:ℂ)*Complex.I
  let c := 1-(2:ℝ)^(-b)
  have ha := hb.trans_le hba
  have hc : 0<c := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hzr : z.re = a := by simp [z,Complex.add_re,Complex.mul_re]
  let V (p : ℕ) := (log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2
  let G (p : ℕ) := smoothPerronGeo p z
  let P (p : ℕ) := (log (p:ℝ):ℂ)^4*G p*(1+4*G p+(G p)^2)/(1-G p)^4
  change ‖∑ p ∈ saddlePrimes y, P p‖ ≤ (6/c^2)*(log y)^2*smoothPerronRealVariance y a
  refine (norm_sum_le _ _).trans ?_
  unfold smoothPerronRealVariance
  change (∑ p ∈ saddlePrimes y, ‖P p‖) ≤ _*(∑ p ∈ saddlePrimes y, V p)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpr,hpy⟩ := mem_saddlePrimes.mp hp
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
  have hp₁ : (1:ℝ)<p := by linarith
  have hp₀ : (0:ℝ)<p := by linarith
  let r := (p:ℝ)^(-a)
  let R := (p:ℝ)^a
  have hr₀ : 0<r := rpow_pos_of_pos hp₀ _
  have hr : r<1 := rpow_lt_one_of_one_lt_of_neg hp₁ (neg_neg_of_pos ha)
  have hG : ‖G p‖=r := by unfold G; rw [smoothPerronGeo_norm hpr,hzr]
  have hR : 1<R := one_lt_rpow hp₁ ha
  have hd : c≤1-r := sub_le_sub_left
    ((rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p) (neg_le_neg hba)).trans
      (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp₂ (by linarith))) _
  have hGd : 1-r≤‖1-G p‖ := by simpa only [norm_one,hG] using norm_sub_norm_le (1:ℂ) (G p)
  have hP : ‖1+4*G p+(G p)^2‖ ≤ 6 := by
    calc
      _ ≤ ‖(1:ℂ)+4*G p‖ + ‖(G p)^2‖ := norm_add_le _ _
      _ ≤ (‖(1:ℂ)‖+‖4*G p‖)+‖(G p)^2‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ _ := by
        simp only [norm_one,norm_mul,norm_pow,hG]
        have h4 : ‖(4:ℂ)‖=4 := by norm_num
        rw [h4]
        nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr.le)]
  have hpL : 0≤log (p:ℝ) := log_nonneg hp₁.le
  have hlog : (log (p:ℝ))^2 ≤ (log y)^2 :=
    pow_le_pow_left₀ hpL (log_le_log hp₀ hpy) _
  have hrV : V p = (log (p:ℝ))^2*r/(1-r)^2 := by
    have h1 : 1-r≠0 := (sub_pos.mpr hr).ne'
    unfold V
    change (log (p:ℝ))^2*R/(R-1)^2 = _
    have hrR : r=R⁻¹ := rpow_neg hp₀.le _
    rw [hrR] at *
    field_simp [hR.ne', (sub_pos.mpr hR).ne']
  have hden : c^2*(1-r)^2 ≤ ‖1-G p‖^4 := by
    calc
      _ ≤ ‖1-G p‖^2*‖1-G p‖^2 := mul_le_mul
        (pow_le_pow_left₀ hc.le (hd.trans hGd) _)
        (pow_le_pow_left₀ (sub_nonneg.mpr hr.le) hGd _) (by positivity) (by positivity)
      _ = _ := by ring
  have hden₀ : 0<c^2*(1-r)^2 := by positivity
  have hlog₄ : (log (p:ℝ))^4 ≤ (log y)^2*(log (p:ℝ))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlog (sq_nonneg (log (p:ℝ)))]
  unfold P
  rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpL,hG]
  calc
    _ ≤ ((log (p:ℝ))^4*r*6)/(c^2*(1-r)^2) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hP (by positivity)) hden₀ hden
    _ ≤ (((log y)^2*(log (p:ℝ))^2)*r*6)/(c^2*(1-r)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlog₄ hr₀.le) (by norm_num)) (by positivity)
    _ = _ := by rw [hrV]; field_simp

end
end Patience.Sharp
