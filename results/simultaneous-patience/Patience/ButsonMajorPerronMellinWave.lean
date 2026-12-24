module
public import Patience.ButsonMajorPerronWeighted
public import Patience.ButsonAnalyticDecay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Drappeau–Shao's actual complex Mellin–Fourier coefficient

The degree-one coefficient in Proposition 4.5, in its exact signed
normalization. The omitted small interval has the literal r^α/α
bound; no estimate of the weighted saddle integral is assumed.
-/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Real Set
open scoped Interval
noncomputable section

/-- The literal coefficient Φ̂(ell,s), analytically continued to
positive real part by the integral used in the source. -/
def smoothMellinWave (ell : ℝ) (z : ℂ) : ℂ :=
  z*∫ t in (0:ℝ)..1, weightedPower t (z-1)*smoothCircleChar (ell*t)

theorem weightedPower_norm {t : ℝ} (ht : 0<t) (z : ℂ) :
    ‖weightedPower t z‖=t^z.re := by
  unfold weightedPower
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    rpow_def_of_pos ht,mul_comm]

private theorem mellinCircle_eq_arch (ell t : ℝ) :
    smoothCircleChar (ell*t)=smoothArchAngular (2*π*ell) t := by
  unfold smoothCircleChar smoothArchAngular
  congr 1
  push_cast
  ring

/-- On the positive real line this is the existing exact source wave,
with the same Fourier sign and (2π) convention. -/
theorem smoothMellinWave_ofReal (ell a : ℝ) :
    smoothMellinWave ell (a:ℂ)=smoothArchWave a ell := by
  unfold smoothMellinWave smoothArchWave
  congr 1
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t ht
  have ht' : 0<t := by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    exact ht.1
  rw [mellinCircle_eq_arch]
  congr 1
  unfold weightedPower
  rw [rpow_def_of_pos ht',Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Scaling the full actual degree-one Mellin transform from the
independent unit variable to the true cutoff. -/
theorem smoothMellinWave_scaled {x : ℝ} (hx : 0<x) {z : ℂ} (hz : z≠0) (δ : ℝ) :
    (∫ t in (0:ℝ)..x, smoothCircleChar (δ*t)*weightedPower t (z-1)) =
      weightedPower x z/z*smoothMellinWave (δ*x) z := by
  let f (t : ℝ) := smoothCircleChar (δ*t)*weightedPower t (z-1)
  have h := intervalIntegral.integral_comp_mul_right (a:=0) (b:=1) f hx.ne'
  rw [zero_mul,one_mul] at h
  have h₁ : (∫ u in (0:ℝ)..1, f (u*x)) =
      weightedPower x (z-1)*∫ u in (0:ℝ)..1,
        weightedPower u (z-1)*smoothCircleChar ((δ*x)*u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hu
    have hu₀ : 0<u := hu.1
    unfold f weightedPower
    rw [log_mul hu₀.ne' hx.ne',Complex.ofReal_add,mul_add,Complex.exp_add]
    rw [show δ*(u*x)=(δ*x)*u by ring]
    ring
  rw [h₁] at h
  have h₂ : (x:ℂ)*weightedPower x (z-1)=weightedPower x z := by
    unfold weightedPower
    have he : (z-1)*(log x:ℂ)=z*(log x:ℂ)-(log x:ℂ) := by ring
    rw [he,Complex.exp_sub,← Complex.ofReal_exp,exp_log hx]
    field_simp
  change (∫ t in (0:ℝ)..x, f t)=_
  calc
    _ = (x:ℂ)*(weightedPower x (z-1)*(∫ t in (0:ℝ)..1,
        weightedPower t (z-1)*smoothCircleChar ((δ*x)*t))) := by
      have lm := congrArg (fun q : ℂ => (x:ℂ)*q) h
      simp only [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
        mul_inv_cancel₀ hx.ne',Complex.ofReal_one,one_mul] at lm
      simpa only [mul_assoc] using lm.symm
    _ = _ := by
      rw [← mul_assoc,h₂]
      unfold smoothMellinWave
      field_simp

private theorem mellinCircle_norm (t : ℝ) : ‖smoothCircleChar t‖=1 := by
  simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]

/-- Actual absolute bound on the omitted initial interval
((0,r]) in the source's weighted transform. -/
theorem smoothMellinWave_initial_interval_bound {r : ℝ} (hr : 0≤r) {z : ℂ}
    (hz : 0<z.re) (δ : ℝ) :
    ‖∫ t in (0:ℝ)..r, smoothCircleChar (δ*t)*weightedPower t (z-1)‖ ≤ r^z.re/z.re := by
  apply (intervalIntegral.norm_integral_le_integral_norm hr).trans
  have he : (∫ t in (0:ℝ)..r, ‖smoothCircleChar (δ*t)*weightedPower t (z-1)‖) =
      ∫ t in (0:ℝ)..r, t^(z.re-1) := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hr] at ht
    rw [norm_mul,mellinCircle_norm,one_mul,weightedPower_norm ht.1,Complex.sub_re,Complex.one_re]
  rw [he,integral_rpow (.inl (by linarith : -1<z.re-1)),sub_add_cancel,
    zero_rpow hz.ne',sub_zero]

end
end Patience.Sharp
