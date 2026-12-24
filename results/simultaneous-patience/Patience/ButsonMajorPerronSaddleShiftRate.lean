module
public import Patience.ButsonMajorPerronMellinWeightedNorm
public import Patience.ButsonMajorPerronShiftBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quantitative saddle perturbations under a small real-cutoff change -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

/-- The source saddle variation follows directly from the genuine
finite saddle equation and the actual terminal variance. -/
theorem smoothSaddle_sub_le_logRatio {t x y : ℝ} (ht : 1<t) (htx : t≤x) (hy : 2≤y) :
    let a := smoothSaddle x y
    let b := smoothSaddle t y
    b-a≤(log x-log t)/friableSaddleVariance y b := by
  dsimp only
  let a := smoothSaddle x y
  let b := smoothSaddle t y
  have hx := ht.trans_le htx
  obtain ⟨ha,haEq⟩ := smoothSaddle_spec hx hy
  obtain ⟨hb,hbEq⟩ := smoothSaddle_spec ht hy
  have hab : a≤b := smoothSaddle_antitone_first ht htx hy
  have hV : 0<friableSaddleVariance y b := friableSaddleVariance_pos hy hb
  apply (le_div_iff₀ hV).mpr
  change (b-a)*friableSaddleVariance y b≤log x-log t
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [heq,sub_self,zero_mul]
    exact sub_nonneg.mpr (log_le_log (zero_lt_one.trans ht) htx)
  have hfC : ContinuousOn (saddlePrimeSum y) (Icc a b) := by
    intro s hs
    exact (hasDerivAt_saddlePrimeSum y (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have hfD : DifferentiableOn ℝ (saddlePrimeSum y) (Ioo a b) := by
    intro s hs
    exact (hasDerivAt_saddlePrimeSum y (ha.trans hs.1)).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,hEq⟩ := exists_deriv_eq_slope (f:=saddlePrimeSum y) hlt hfC hfD
  rw [(hasDerivAt_saddlePrimeSum y (ha.trans hs.1)).deriv,haEq,hbEq] at hEq
  have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hEq
  have hVb : friableSaddleVariance y b≤friableSaddleVariance y s :=
    friableSaddleVariance_antitone y (ha.trans hs.1) hb hs.2.le
  have H := mul_le_mul_of_nonneg_left hVb (sub_nonneg.mpr hab)
  nlinarith only [H,he]

/-- Actual Fourier multiplier variation along the real saddle
interval. The decay is evaluated at the smaller real part. -/
theorem smoothArchWave_sub_le_shift {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ (ell a s : ℝ), b≤a → a≤s → s≤1 →
      ‖smoothArchWave s ell-smoothArchWave a ell‖≤C*(1+|ell|)^(ε-a)*(s-a) := by
  obtain ⟨C,hC,hM⟩ := smoothMellinWave_oscillatory_two_derivatives hε hb
  refine ⟨C,hC,?_⟩
  intro ell a s ha has hs₁
  let f (t : ℝ) := smoothMellinWave ell (t:ℂ)
  let D (t : ℝ) := smoothMellinMoment ell 0 (t:ℂ)+(t:ℂ)*smoothMellinMoment ell 1 (t:ℂ)
  have hd (t : ℝ) (ht : t∈Icc a s) : HasDerivAt f (D t) t := by
    have ht₀ : 0<t := hε.trans (hb.trans_le (ha.trans ht.1))
    exact (hasDerivAt_smoothMellinWave (by simpa only [Complex.ofReal_re] : 0<(t:ℂ).re) ell).comp_ofReal
  have hQ : 1≤1+|ell| := le_add_of_nonneg_right (abs_nonneg _)
  have hB (t : ℝ) (ht : t∈Ico a s) : ‖D t‖≤C*(1+|ell|)^(ε-a) := by
    have H := (hM ell (t:ℂ) (by simpa only [Complex.ofReal_re] using ha.trans ht.1)
      (by simpa only [Complex.ofReal_re] using ht.2.le.trans hs₁) (by simp)).2.1
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [Complex.ofReal_re]
    exact rpow_le_rpow_of_exponent_le hQ (sub_le_sub_left ht.1 ε)
  have hI := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=f) (f':=D) (a:=a) (b:=s)
    (fun t ht => (hd t ht).hasDerivWithinAt) hB s ⟨has,le_rfl⟩
  simpa only [f,smoothMellinWave_ofReal] using hI

end
end Patience.Sharp
