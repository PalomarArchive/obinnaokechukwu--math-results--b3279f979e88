module
public import Patience.ButsonMajorPerronMellinDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Absolute logarithmic weights in the source Mellin split -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- Uniform bound absorbing a fixed logarithmic weight into a
selectable arbitrarily small power, with explicit constant. -/
theorem smoothMellin_logPow_le_rpow {ε t : ℝ} (hε : 0<ε) (ht : 0<t) (ht₁ : t≤1)
    (j : ℕ) :
    |log t|^j≤(j.factorial:ℝ)/ε^j*t^(-ε) := by
  have hlog : log t≤0 := log_nonpos ht.le ht₁
  rw [abs_of_nonpos hlog,rpow_def_of_pos ht]
  have h0 : 0≤ε*(-log t) := mul_nonneg hε.le (neg_nonneg.mpr hlog)
  have hF : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := Real.pow_div_factorial_le_exp _ h0 j
  rw [mul_pow,show ε*(-log t)=log t*(-ε) by ring] at h
  have he : 0<ε^j := pow_pos hε _
  have h' := (div_le_iff₀ hF).mp h
  apply (mul_le_mul_iff_right₀ he).mp
  refine h'.trans_eq ?_
  field_simp

/-- The actual near-endpoint logarithmic moment is integrably
dominated by the source power with any positive loss ε<Re(s). -/
theorem smoothMellinMoment_near_bound {ε r : ℝ} (hε : 0<ε) (hr : 0≤r) (hr₁ : r≤1)
    {z : ℂ} (hz : ε<z.re) (ell : ℝ) (j : ℕ) :
    ‖∫ t in (0:ℝ)..r, weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t))‖ ≤
      ((j.factorial:ℝ)/ε^j)*(r^(z.re-ε)/(z.re-ε)) := by
  let C := (j.factorial:ℝ)/ε^j
  let g (t : ℝ) := C*t^(z.re-ε-1)
  have hA : 0<z.re-ε := sub_pos.mpr hz
  have hC : 0≤C := by unfold C; positivity
  have hh (t : ℝ) (ht : t∈Ioc (0:ℝ) r) :
      ‖weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t))‖≤g t := by
    have hN : ‖smoothCircleChar (ell*t)‖=1 := by
      simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
    rw [norm_mul,norm_mul,weightedPower_norm ht.1,Complex.sub_re,Complex.one_re,
      hN,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ t^(z.re-1)*(C*t^(-ε)) :=
        mul_le_mul_of_nonneg_left (smoothMellin_logPow_le_rpow hε ht.1 (ht.2.trans hr₁) j)
          (rpow_nonneg ht.1.le _)
      _ = g t := by
        unfold g
        rw [mul_left_comm,← rpow_add ht.1,show z.re-1 + -ε=z.re-ε-1 by ring]
  have hg : IntervalIntegrable g volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<z.re-ε-1)).const_mul C
  refine (intervalIntegral.norm_integral_le_of_norm_le hr
    (Filter.Eventually.of_forall hh) hg).trans_eq ?_
  unfold g
  rw [intervalIntegral.integral_const_mul,integral_rpow (.inl (by linarith : -1<z.re-ε-1)),
    sub_add_cancel,zero_rpow hA.ne',sub_zero]

end
end Patience.Sharp
