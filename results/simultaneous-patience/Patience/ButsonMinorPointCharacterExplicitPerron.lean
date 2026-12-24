module
public import Patience.ButsonMinorPointCharacterMangoldt
public import Patience.ButsonMajorPerronContour
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Right-half-plane Perron expansion for the actual signed Mangoldt sum

The source explicit formula starts from the negative logarithmic
derivative of Dirichlet L(s,χ), initially to the right of one. This
does not shift the contour past a zero or assert any prime estimate.
-/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Real
open scoped Topology
noncomputable section

/-- Actual complex von Mangoldt coefficient in the explicit formula. -/
def smoothCharacterMangoldtCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  χ (n:ZMod m)*(ArithmeticFunction.vonMangoldt n:ℂ)

/-- Exact log-derivative of the continued Dirichlet character L-function. -/
def smoothCharacterMangoldtLogDerivative {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  -deriv χ.LFunction s/χ.LFunction s

/-- The actual signed source Dirichlet series at any Re(s)>1. -/
theorem smoothCharacterMangoldtLogDerivative_eq_LSeries {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1<s.re) :
    smoothCharacterMangoldtLogDerivative χ s = LSeries (smoothCharacterMangoldtCoeff χ) s := by
  rw [smoothCharacterMangoldtLogDerivative,DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm

private theorem mangoldtGeo_eq_term (f : ℕ → ℂ) (hf : f 0=0) (n : ℕ) (s : ℂ) :
    f n*smoothPerronGeo n s = LSeries.term f s n := by
  by_cases hn : n=0
  · simp [hn,hf]
  rw [LSeries.term_of_ne_zero hn,smoothPerronGeo,div_eq_mul_inv,← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),← Complex.ofReal_natCast,
    ← Complex.ofReal_log (show 0≤(n:ℝ) by positivity)]
  congr 2
  rw [mul_comm]

private theorem mangoldtCoeff_zero {m : ℕ} (χ : DirichletCharacter ℂ m) :
    smoothCharacterMangoldtCoeff χ 0=0 := by simp [smoothCharacterMangoldtCoeff]

private theorem plainMangoldtCoeff_zero : ((ArithmeticFunction.vonMangoldt 0:ℝ):ℂ)=0 := by simp

private theorem mangoldtGeo_norm (n : ℕ) {s : ℂ} (hn : 0<n) :
    ‖smoothPerronGeo n s‖=(n:ℝ)^(-s.re) := by
  rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos (show (0:ℝ)<n by exact_mod_cast hn)]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

/-- Literal right-abscissa signed Mangoldt Perron contour. -/
def smoothCharacterMangoldtContour (x a T : ℝ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) : ℂ :=
  (2*(π:ℂ))⁻¹*∫ t in Icc (-T) T,
    Complex.exp (smoothPerronLine a t*(log x:ℂ))*
      smoothCharacterMangoldtLogDerivative χ (smoothPerronLine a t)/smoothPerronLine a t

/-- Exact termwise integration of the genuine signed Mangoldt contour.
This leaves no unproved interchange of a series and integral. -/
theorem smoothCharacterMangoldtContour_eq_tsum {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {x a : ℝ} (hx : 0<x) (ha : 1<a) (T : ℝ) :
    smoothCharacterMangoldtContour x a T χ =
      ∑' n : ℕ,smoothCharacterMangoldtCoeff χ n*smoothPerronScalar a T (x/(n:ℝ)) := by
  let S := Icc (-T) T
  let μ := volume.restrict S
  let z := smoothPerronLine a
  let A := smoothCharacterMangoldtCoeff χ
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
    rw [← mangoldtGeo_eq_term (fun k => (ArithmeticFunction.vonMangoldt k:ℂ))
      plainMangoldtCoeff_zero n (a:ℂ)]
    by_cases hn : n=0
    · simp [hn,W]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hLambda n),
      mangoldtGeo_norm n (Nat.pos_of_ne_zero hn),Complex.ofReal_re]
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
    · simp [hn,A,W,mangoldtCoeff_zero]
    unfold A smoothCharacterMangoldtCoeff
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hLambda n),mangoldtGeo_norm n (Nat.pos_of_ne_zero hn),hzRe]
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
  have hsum (t : ℝ) :
      (∑' n,F n t)=Complex.exp (z t*(log x:ℂ))*smoothCharacterMangoldtLogDerivative χ (z t)/z t := by
    have h' : 1<(z t).re := by rwa [hzRe]
    rw [smoothCharacterMangoldtLogDerivative_eq_LSeries χ h',LSeries]
    unfold F
    simp_rw [mangoldtGeo_eq_term A (mangoldtCoeff_zero χ)]
    rw [tsum_mul_left]
    ring
  have hF (n : ℕ) (t : ℝ) :
      F n t = A n*(Complex.exp (z t*(log (x/(n:ℝ)):ℂ))/z t) := by
    by_cases hn : n=0
    · simp [hn,F,A,mangoldtCoeff_zero]
    unfold F smoothPerronGeo
    rw [log_div hx.ne' (by exact_mod_cast hn),Complex.ofReal_sub,mul_sub,
      sub_eq_add_neg,Complex.exp_add]
    rw [show -(z t*(log (n:ℝ):ℂ)) = -z t*(log (n:ℝ):ℂ) by ring]
    ring
  unfold smoothCharacterMangoldtContour smoothPerronScalar
  change (2*(π:ℂ))⁻¹*(∫ t,Complex.exp (z t*(log x:ℂ))*
      smoothCharacterMangoldtLogDerivative χ (z t)/z t ∂μ) =
    ∑' n,A n*((2*(π:ℂ))⁻¹*(∫ t,Complex.exp (z t*(log (x/(n:ℝ)):ℂ))/z t ∂μ))
  simp_rw [mul_left_comm (A _),← integral_const_mul,← hF,← hsum]
  simp_rw [integral_const_mul]
  rw [← hseries.tsum_eq]
  exact (hseries.summable.tsum_mul_left _).symm

end
end Patience.Sharp
