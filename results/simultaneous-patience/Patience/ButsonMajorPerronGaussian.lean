module
public import Patience.ButsonMajorPerronDirichlet
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact Gaussian transform in the Hildebrand–Tenenbaum short-interval proof -/

@[expose] public section
namespace Patience.Sharp
open Real MeasureTheory
noncomputable section

/-- The precise shifted Gaussian transformation in the proof of HT
Lemma 9. Here u is the logarithm of x/n and Z is the short interval's
reciprocal relative width. -/
theorem smoothPerron_gaussian_laplace (a u : ℝ) {Z : ℝ} (hZ : 0<Z) :
    (∫ t : ℝ, Complex.exp ((-1/(2*(Z:ℂ)^2))*(t:ℂ)^2 +
      Complex.I*((u+a/Z^2:ℝ):ℂ)*(t:ℂ) + (a*u:ℝ))) =
      ((√(2*π)*Z:ℝ):ℂ) * Complex.exp ((-a^2/(2*Z^2)-(Z*u)^2/2:ℝ):ℂ) := by
  let b : ℝ := -1/(2*Z^2)
  let c : ℂ := Complex.I*((u+a/Z^2:ℝ):ℂ)
  have hb : b<0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hb' : ((b:ℂ)).re<0 := by simpa only [Complex.ofReal_re] using hb
  have hbc : (b:ℂ) = -1/(2*(Z:ℂ)^2) := by
    unfold b
    push_cast
    ring
  have h := integral_cexp_quadratic hb' c (a*u:ℝ)
  rw [hbc] at h
  change _ = _ at h
  rw [h]
  have hnorm : (π:ℂ)/(-(-1/(2*(Z:ℂ)^2)))=((2*π*Z^2:ℝ):ℂ) := by
    push_cast
    have hZc : (Z:ℂ)≠0 := by exact_mod_cast hZ.ne'
    field_simp
  rw [hnorm]
  have hcReal : ((((2*π*Z^2:ℝ):ℂ))^(1/2:ℂ)) = ((√(2*π)*Z:ℝ):ℂ) := by
    have he : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
    rw [he]
    rw [← Complex.ofReal_cpow (show 0≤2*π*Z^2 by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity : 0≤2*π),Real.sqrt_sq hZ.le]
  rw [hcReal]
  congr 2
  unfold c
  push_cast
  rw [mul_pow,Complex.I_sq]
  have hZc : (Z:ℂ)≠0 := by exact_mod_cast hZ.ne'
  field_simp
  ring

end
end Patience.Sharp
