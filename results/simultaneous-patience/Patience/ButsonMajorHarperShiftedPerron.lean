module
public import Patience.ButsonMinorPointCharacterExplicitPerron
public import Patience.ButsonMajorHarperNormalMangoldt

/-! # Ordinary Dirichlet L-function Perron at a complex frequency

Harper Appendix A.1 starts with −L'/L at s+it, integrated against
X^s/s with Re(s)>1. The shifted ordinate is literal, the factor
n^(-it) is not approximated, and termwise integration uses absolute
convergence on the right line. No contour-crossing or zero sum is
asserted by this module. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Real
open scoped Topology
noncomputable section

private theorem normalShiftedGeo_eq_term (f : ℕ → ℂ) (hf : f 0=0) (n : ℕ) (s : ℂ) :
    f n*smoothPerronGeo n s = LSeries.term f s n := by
  by_cases hn : n=0
  · simp [hn,hf]
  rw [LSeries.term_of_ne_zero hn,smoothPerronGeo,div_eq_mul_inv,← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),← Complex.ofReal_natCast,
    ← Complex.ofReal_log (show 0≤(n:ℝ) by positivity)]
  congr 2
  rw [mul_comm]

private theorem normalPlainMangoldtCoeff_zero : ((ArithmeticFunction.vonMangoldt 0:ℝ):ℂ)=0 := by simp

private theorem normalShiftedGeo_norm (n : ℕ) {s : ℂ} (hn : 0<n) :
    ‖smoothPerronGeo n s‖=(n:ℝ)^(-s.re) := by
  rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos (show (0:ℝ)<n by exact_mod_cast hn)]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

private def normalShiftedCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) (τ : ℝ)
    (n : ℕ) : ℂ :=
  smoothCharacterMangoldtCoeff χ n*smoothPerronGeo n ((τ:ℂ)*Complex.I)

private theorem normalShiftedCoeff_zero {m : ℕ} (χ : DirichletCharacter ℂ m) (τ : ℝ) :
    normalShiftedCoeff χ τ 0=0 := by simp [normalShiftedCoeff,smoothCharacterMangoldtCoeff]

/-- The right-side Perron contour for the actual complex-frequency Λ prefix.
The kernel denominator is a+it; only the Dirichlet logarithmic derivative
is shifted to a+i(t+τ). -/
def smoothHarperShiftedMangoldtContour (x a T τ : ℝ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) : ℂ :=
  (2*(π:ℂ))⁻¹*∫ t in Icc (-T) T,
    Complex.exp (smoothPerronLine a t*(log x:ℂ))*
      smoothCharacterMangoldtLogDerivative χ (smoothPerronLine a t+(τ:ℂ)*Complex.I)/
      smoothPerronLine a t

/-- The actual shifted logarithmic derivative has the exact ordinary
Λχ coefficients multiplied by n^(-iτ) in the Perron expansion. -/
theorem smoothHarperShiftedMangoldtContour_eq_tsum {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {x a : ℝ} (hx : 0<x) (ha : 1<a) (T τ : ℝ) :
    smoothHarperShiftedMangoldtContour x a T τ χ =
      ∑' n : ℕ, smoothCharacterMangoldtCoeff χ n*smoothPerronGeo n ((τ:ℂ)*Complex.I)*
        smoothPerronScalar a T (x/(n:ℝ)) := by
  let S := Icc (-T) T
  let μ := volume.restrict S
  let z := smoothPerronLine a
  let A := normalShiftedCoeff χ τ
  let F (n : ℕ) (t : ℝ) := (Complex.exp (z t*(log x:ℂ))/z t)*
      (A n*smoothPerronGeo n (z t))
  let W (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)
  have ha₀ : 0<a := by linarith
  have hzRe (t : ℝ) : (z t).re=a := by simp [z,smoothPerronLine,Complex.mul_re]
  have hz₀ (t : ℝ) : z t≠0 := by
    intro h
    exact ha₀.ne' (by simpa only [hzRe,Complex.zero_re] using congrArg Complex.re h)
  have hzcont : Continuous z := by unfold z smoothPerronLine; fun_prop
  have hFcont (n : ℕ) : Continuous (F n) := by
    unfold F smoothPerronGeo
    exact ((by fun_prop : Continuous (fun t => Complex.exp (z t*(log x:ℂ)))).div
      hzcont hz₀).mul (by fun_prop)
  have hInt (n : ℕ) : Integrable (F n) μ := (hFcont n).continuousOn.integrableOn_Icc
  have hLambda (n : ℕ) : 0≤ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hWsum : Summable W := by
    have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (a:ℂ)) (by simpa only [Complex.ofReal_re] using ha)
    unfold LSeriesSummable at hs
    have ht := hs.norm
    apply ht.congr
    intro n
    rw [← normalShiftedGeo_eq_term (fun k => (ArithmeticFunction.vonMangoldt k:ℂ))
      normalPlainMangoldtCoeff_zero n (a:ℂ)]
    by_cases hn : n=0
    · simp [hn,W]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hLambda n),
      normalShiftedGeo_norm n (Nat.pos_of_ne_zero hn),Complex.ofReal_re]
  let B := x^a/a
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖≤B*W n := by
    have hZ : a≤‖z t‖ := by simpa only [hzRe] using Complex.re_le_norm (z t)
    have hX : ‖Complex.exp (z t*(log x:ℂ))/z t‖≤B := by
      unfold B
      rw [norm_div,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
        sub_zero,hzRe,mul_comm a,← rpow_def_of_pos hx]
      exact div_le_div_of_nonneg_left (by positivity) ha₀ hZ
    unfold F
    rw [norm_mul]
    refine mul_le_mul hX ?_ (norm_nonneg _) (by unfold B; positivity)
    by_cases hn : n=0
    · simp [hn,A,W,normalShiftedCoeff_zero]
    have he : ‖smoothPerronGeo n ((τ:ℂ)*Complex.I)‖=1 := by
      rw [normalShiftedGeo_norm n (Nat.pos_of_ne_zero hn)]
      simp [Complex.mul_re]
    unfold A normalShiftedCoeff smoothCharacterMangoldtCoeff
    rw [norm_mul,norm_mul,norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hLambda n),normalShiftedGeo_norm n (Nat.pos_of_ne_zero hn),hzRe]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hLambda n) (χ.norm_le_one _))
      (by positivity)
  have hμ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (Icc (-T) T))
    infer_instance
  have hbound (n : ℕ) :
      (∫ t, ‖F n t‖ ∂μ)≤(B*μ.real univ)*W n := by
    calc
      _ ≤ ∫ _,B*W n ∂μ := integral_mono (hInt n).norm (integrable_const _) (hnorm n)
      _ = _ := by rw [integral_const,smul_eq_mul]; ring
  have hnSumm : Summable (fun n => ∫ t,‖F n t‖ ∂μ) :=
    (hWsum.mul_left _).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hbound
  have hseries := MeasureTheory.hasSum_integral_of_summable_integral_norm hInt hnSumm
  have hgeo (n : ℕ) (t : ℝ) :
      A n*smoothPerronGeo n (z t) =
        LSeries.term (smoothCharacterMangoldtCoeff χ) (z t+(τ:ℂ)*Complex.I) n := by
    have h0 : smoothCharacterMangoldtCoeff χ 0=0 := by simp [smoothCharacterMangoldtCoeff]
    rw [← normalShiftedGeo_eq_term _ h0]
    unfold A normalShiftedCoeff smoothPerronGeo
    rw [show -(z t+(τ:ℂ)*Complex.I)*(log (n:ℝ):ℂ)=
       -((τ:ℂ)*Complex.I)*(log (n:ℝ):ℂ)+(-z t)*(log (n:ℝ):ℂ) by ring,Complex.exp_add]
    ring
  have hsum (t : ℝ) :
      (∑' n,F n t)=Complex.exp (z t*(log x:ℂ))*
        smoothCharacterMangoldtLogDerivative χ (z t+(τ:ℂ)*Complex.I)/z t := by
    have h' : 1<(z t+(τ:ℂ)*Complex.I).re := by
      simpa [Complex.add_re,Complex.mul_re,hzRe] using ha
    rw [smoothCharacterMangoldtLogDerivative_eq_LSeries χ h',LSeries]
    unfold F
    simp_rw [hgeo]
    rw [tsum_mul_left]
    ring
  have hF (n : ℕ) (t : ℝ) :
      F n t = A n*(Complex.exp (z t*(log (x/(n:ℝ)):ℂ))/z t) := by
    by_cases hn : n=0
    · simp [hn,F,A,normalShiftedCoeff_zero]
    unfold F smoothPerronGeo
    rw [log_div hx.ne' (by exact_mod_cast hn),Complex.ofReal_sub,mul_sub,
      sub_eq_add_neg,Complex.exp_add]
    rw [show -(z t*(log (n:ℝ):ℂ)) = -z t*(log (n:ℝ):ℂ) by ring]
    ring
  unfold smoothHarperShiftedMangoldtContour smoothPerronScalar
  change (2*(π:ℂ))⁻¹*(∫ t,Complex.exp (z t*(log x:ℂ))*
      smoothCharacterMangoldtLogDerivative χ (z t+(τ:ℂ)*Complex.I)/z t ∂μ) =
    ∑' n,A n*((2*(π:ℂ))⁻¹*(∫ t,Complex.exp (z t*(log (x/(n:ℝ)):ℂ))/z t ∂μ))
  simp_rw [mul_left_comm (A _),← integral_const_mul,← hF,← hsum]
  simp_rw [integral_const_mul]
  rw [← hseries.tsum_eq]
  exact (hseries.summable.tsum_mul_left _).symm

end
end Patience.Sharp
