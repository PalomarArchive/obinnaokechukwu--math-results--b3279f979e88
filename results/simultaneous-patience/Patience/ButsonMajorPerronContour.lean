module
public import Patience.ButsonMajorPerronDirichlet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact termwise expansion on the truncated Perron segment -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory Real
noncomputable section

/-- Vertical point on the actual contour with fixed real abscissa. -/
def smoothPerronLine (a t : ℝ) : ℂ := (a:ℂ)+(t:ℂ)*Complex.I

/-- Scalar truncated Perron kernel, obtained by parametrizing ds=i dt. -/
def smoothPerronScalar (a T z : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ t in Icc (-T) T,
    Complex.exp (smoothPerronLine a t*(log z:ℂ))/smoothPerronLine a t

/-- The actual truncated contour integral for the finite friable product. -/
def smoothPerronContour (x y a T : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ t in Icc (-T) T,
    Complex.exp (smoothPerronLine a t*(log x:ℂ))*
      smoothPerronEuler y (smoothPerronLine a t)/smoothPerronLine a t

private theorem smoothPerronLine_re (a t : ℝ) : (smoothPerronLine a t).re = a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem smoothPerronLine_ne {a : ℝ} (ha : 0<a) (t : ℝ) :
    smoothPerronLine a t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [smoothPerronLine_re,Complex.zero_re] at h'
  exact ha.ne' h'

/-- The source contour is the absolutely convergent sum of its
scalar kernels at x/n. This is exact before numerical Perron error
bounds, so it has no endpoint approximation hidden in it. -/
theorem smoothPerronContour_eq_tsum {x a : ℝ} (hx : 0<x) (ha : 0<a) (y T : ℝ) :
    smoothPerronContour x y a T =
      ∑' n : Nat.factoredNumbers (saddlePrimes y), smoothPerronScalar a T (x/(n.val:ℝ)) := by
  let S := Icc (-T) T
  let μ := volume.restrict S
  let z := smoothPerronLine a
  let F (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :=
    Complex.exp (z t*(log x:ℂ)) / z t * smoothPerronGeo n.val (z t)
  have hn₀ (n : Nat.factoredNumbers (saddlePrimes y)) : (0:ℝ)<n.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have hna (t : ℝ) : 0<(z t).re := by rwa [smoothPerronLine_re]
  have hzcont : Continuous z := by unfold z smoothPerronLine; fun_prop
  have hFcont (n) : Continuous (F n) := by
    unfold F smoothPerronGeo
    apply Continuous.mul
    · exact (by fun_prop : Continuous (fun t => Complex.exp (z t*(log x:ℂ)))).div
        hzcont (smoothPerronLine_ne ha)
    · fun_prop
  have hInt (n) : Integrable (F n) μ := (hFcont n).continuousOn.integrableOn_Icc
  let B := x^a/a
  have hnorm (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :
      ‖F n t‖ ≤ B*((n.val:ℝ)^(-a)) := by
    have hzl : a≤‖z t‖ := by rw [← smoothPerronLine_re a t]; exact Complex.re_le_norm _
    have hN : ‖smoothPerronGeo n.val (z t)‖ = (n.val:ℝ)^(-a) := by
      rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos (hn₀ n)]
      congr 1
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [smoothPerronLine_re,mul_comm]
    unfold F B
    rw [norm_mul,norm_div,hN,Complex.norm_exp,rpow_def_of_pos hx]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [smoothPerronLine_re,mul_comm a]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (exp_pos _).le ha hzl) (by positivity)
  have hμ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (Icc (-T) T))
    infer_instance
  have hint_bnd (n : Nat.factoredNumbers (saddlePrimes y)) :
      (∫ t, ‖F n t‖ ∂μ) ≤ (B*μ.real univ)*((n.val:ℝ)^(-a)) := by
    calc
      _ ≤ ∫ _, B*((n.val:ℝ)^(-a)) ∂μ := integral_mono (hInt n).norm (integrable_const _) (hnorm n)
      _ = _ := by rw [integral_const,smul_eq_mul]; ring
  have hsumm : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) :=
    ((hasSum_friableRealZeta y ha).summable.mul_left (B*μ.real univ)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) hint_bnd
  have hseries := MeasureTheory.hasSum_integral_of_summable_integral_norm hInt hsumm
  have hsum (t : ℝ) :
      (∑' n, F n t) =
      Complex.exp (z t*(log x:ℂ))*smoothPerronEuler y (z t)/z t := by
    rw [show Complex.exp (z t*(log x:ℂ))*smoothPerronEuler y (z t)/z t =
      (Complex.exp (z t*(log x:ℂ))/z t)*smoothPerronEuler y (z t) by ring]
    exact ((hasSum_smoothPerronEuler y (hna t)).mul_left _).tsum_eq
  have hF (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :
      F n t = Complex.exp (z t*(log (x/(n.val:ℝ)):ℂ))/z t := by
    unfold F smoothPerronGeo
    rw [log_div hx.ne' (hn₀ n).ne',Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add]
    have he : -(z t*(log (n.val:ℝ):ℂ)) = -z t*(log (n.val:ℝ):ℂ) := by ring
    rw [he]
    ring
  unfold smoothPerronContour smoothPerronScalar
  change (2*(π:ℂ))⁻¹ * (∫ t, Complex.exp (z t*(log x:ℂ))*smoothPerronEuler y (z t)/z t ∂μ) =
    ∑' n : Nat.factoredNumbers (saddlePrimes y), (2*(π:ℂ))⁻¹ *
      (∫ t, Complex.exp (z t*(log (x/(n.val:ℝ)):ℂ))/z t ∂μ)
  simp_rw [← hF, ← hsum]
  rw [← hseries.tsum_eq]
  exact (hseries.summable.tsum_mul_left _).symm

end
end Patience.Sharp
