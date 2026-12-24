module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Exact signed cancellation and Gaussian moment scaling -/

@[expose] public section
namespace Patience.Sharp
open Real MeasureTheory
open scoped Interval
noncomputable section

/-- The literal signed linear Gaussian contribution vanishes on the
symmetric finite segment used by the source. -/
theorem smoothPerron_gaussian_linear_integral (H V : ℝ) (B : ℂ) :
    (∫ t in -H..H, ((exp (-(V*t^2/2)):ℝ):ℂ)*((t:ℂ)*B))=0 := by
  let f (t : ℝ) := ((exp (-(V*t^2/2)):ℝ):ℂ)*((t:ℂ)*B)
  have h := intervalIntegral.integral_comp_neg (f:=f) (a:=-H) (b:=H)
  rw [neg_neg] at h
  have hn : (fun t => f (-t))=fun t => -f t := by
    funext t
    unfold f
    simp only [neg_sq, Complex.ofReal_neg]
    ring
  rw [hn,intervalIntegral.integral_neg] at h
  have hz : (∫ t in -H..H,f t)+(∫ t in -H..H,f t)=0 := by
    linear_combination -h
  have ht : (2:ℂ)*(∫ t in -H..H,f t)=0 := by simpa only [two_mul] using hz
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- Uniform moment scaling for the genuine Gaussian on ℝ. -/
theorem smoothPerron_gaussian_moment_scale {c V : ℝ} (_hc : 0<c) (hV : 0<V) (j : ℕ) :
    (∫ t : ℝ, t^(2*j)*exp (-(c*V)*t^2)) =
      (∫ t : ℝ,t^(2*j)*exp (-c*t^2))/((√V)^(2*j+1)) := by
  let S := √V
  let g (t : ℝ) := t^(2*j)*exp (-c*t^2)
  have hS : 0<S := sqrt_pos.mpr hV
  have hS₂ : S^2=V := sq_sqrt hV.le
  have h := MeasureTheory.Measure.integral_comp_mul_left g S
  rw [abs_of_pos (inv_pos.mpr hS),smul_eq_mul] at h
  have he : (fun t : ℝ => g (S*t))=
      fun t : ℝ => S^(2*j)*(t^(2*j)*exp (-(c*V)*t^2)) := by
    funext t
    unfold g
    rw [mul_pow,mul_assoc,mul_pow,hS₂]
    congr 2
    ring
  rw [he,integral_const_mul] at h
  change (∫ t : ℝ, t^(2*j)*exp (-(c*V)*t^2))= (∫ t : ℝ,g t)/(S^(2*j+1))
  rw [pow_succ]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hS.ne') hS.ne')).mpr
  calc
    _ = S*(S^(2*j)*(∫ t : ℝ,t^(2*j)*exp (-(c*V)*t^2))) := by ring
    _ = _ := by rw [h,← mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]

/-- Ordinary integrability for the genuine even absolute moments. -/
theorem smoothPerron_gaussian_moment_integrable {c : ℝ} (hc : 0<c) (j : ℕ) :
    Integrable (fun t : ℝ => t^(2*j)*exp (-c*t^2)) := by
  have H := integrable_rpow_mul_exp_neg_mul_sq (s:=((2*j:ℕ):ℝ)) hc (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using H

end
end Patience.Sharp
