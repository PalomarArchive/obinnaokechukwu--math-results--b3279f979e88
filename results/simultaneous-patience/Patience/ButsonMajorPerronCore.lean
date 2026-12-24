module
public import Patience.ButsonMajorPerronCubicBound
public import Patience.ButsonMajorPerronContour
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Standardized central integrand and signed Gaussian limit -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

/-- The true central integrand after τ=t/√σ₂ and division by its
positive zero-frequency saddle value. -/
def smoothPerronCentralNormalized (x y t : ℝ) : ℂ :=
  let a := smoothSaddle x y
  let z := smoothPerronLine a (t/(√(smoothPerronRealVariance y a)))
  Complex.exp (smoothPerronPhase x y z-smoothPerronPhase x y (a:ℂ))*((a:ℂ)/z)

/-- The actual central region in standardized frequency. -/
def smoothPerronCentralStandardized (x y : ℝ) : ℝ → ℂ :=
  let R := (√(smoothPerronRealVariance y (smoothSaddle x y)))/log y
  (Icc (-R) R).indicator (smoothPerronCentralNormalized x y)

private theorem core_line_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem core_line_ne {a : ℝ} (ha : 0<a) (t : ℝ) : smoothPerronLine a t≠0 := by
  intro h
  exact ha.ne' (by simpa only [core_line_re,Complex.zero_re] using congrArg Complex.re h)

private theorem core_var_nonneg (y a : ℝ) : 0≤smoothPerronRealVariance y a := by
  unfold smoothPerronRealVariance
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem core_phase_continuous (x : ℝ) {a : ℝ} (ha : 0<a) (y : ℝ) :
    Continuous (fun τ : ℝ => smoothPerronPhase x y (smoothPerronLine a τ)) := by
  have hline : Continuous (smoothPerronLine a) := by unfold smoothPerronLine; fun_prop
  have hLog : Continuous (fun τ : ℝ => smoothPerronLog y (smoothPerronLine a τ)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := smoothPerronLog_hasDerivAt y (z:=smoothPerronLine a t)
      (by rwa [core_line_re])
    exact h.continuousAt.comp hline.continuousAt
  unfold smoothPerronPhase
  exact (by fun_prop : Continuous (fun τ => smoothPerronLine a τ*(log x:ℂ))).add hLog

theorem smoothPerronCentralStandardized_measurable {x y : ℝ} (ha : 0<smoothSaddle x y) :
    AEStronglyMeasurable (smoothPerronCentralStandardized x y) volume := by
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  have hS : Continuous (fun t : ℝ => smoothPerronLine a (t/√V)) := by unfold smoothPerronLine; fun_prop
  have hc : Continuous (fun t : ℝ => smoothPerronPhase x y (smoothPerronLine a (t/√V))) :=
    (core_phase_continuous x ha y).comp' (by fun_prop : Continuous (fun t : ℝ => t/√V))
  have hN : Continuous (smoothPerronCentralNormalized x y) := by
    change Continuous (fun t => Complex.exp (smoothPerronPhase x y
      (smoothPerronLine a (t/√V))-smoothPerronPhase x y (a:ℂ))*
        ((a:ℂ)/smoothPerronLine a (t/√V)))
    exact (hc.sub continuous_const).cexp.mul (continuous_const.div hS (fun t => core_line_ne ha _))
  unfold smoothPerronCentralStandardized
  exact hN.aestronglyMeasurable.indicator measurableSet_Icc

private theorem norm_core_phase_factor {x y b : ℝ} (hb : 0<b) (ha : b≤smoothSaddle x y)
    (hy : 2≤y) (τ : ℝ) (ht : |τ| *log y≤1) :
    let a := smoothSaddle x y
    let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
    ‖Complex.exp (smoothPerronPhase x y (smoothPerronLine a τ)-
       smoothPerronPhase x y (a:ℂ))‖ ≤ exp (-c*τ^2*smoothPerronRealVariance y a) := by
  dsimp only
  let a := smoothSaddle x y
  let z := smoothPerronLine a τ
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  have ha₀ := hb.trans_le ha
  have hz : 0<z.re := by rwa [core_line_re]
  have he : ‖Complex.exp (z*(log x:ℂ))‖=exp (a*log x) := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,core_line_re,z]
  have he₀ : ‖Complex.exp ((a:ℂ)*(log x:ℂ))‖=exp (a*log x) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
  rw [Complex.exp_sub,norm_div,smoothPerronPhase_exp x y hz,
    smoothPerronPhase_exp x y (show 0<(a:ℂ).re by simpa only [Complex.ofReal_re]),
    smoothPerronEuler_ofReal,norm_mul,norm_mul,he,he₀,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (friableRealZeta_pos y ha₀)]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']
  exact (div_le_iff₀ (friableRealZeta_pos y ha₀)).mpr
    (by rw [mul_comm]; exact smoothPerronEuler_central_damping hb ha hy ht)

theorem smoothPerronCentralStandardized_bound {x y b : ℝ} (hb : 0<b)
    (ha : b≤smoothSaddle x y) (hy : 2≤y)
    (hV : 0<smoothPerronRealVariance y (smoothSaddle x y)) (t : ℝ) :
    let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
    ‖smoothPerronCentralStandardized x y t‖ ≤ exp (-c*t^2) := by
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  let R := √V/log y
  let τ := t/√V
  have ha₀ := hb.trans_le ha
  have hL := log_pos (by linarith : 1<y)
  have hS := sqrt_pos.mpr hV
  have hτV : τ^2*V=t^2 := by
    unfold τ
    rw [div_pow,sq_sqrt hV.le,div_mul_cancel₀ _ hV.ne']
  change ‖(Icc (-R) R).indicator (smoothPerronCentralNormalized x y) t‖ ≤ exp (-c*t^2)
  by_cases ht : t∈Icc (-R) R
  · rw [indicator_of_mem ht]
    have hτ : |τ| *log y≤1 := by
      have h := abs_le.mpr ht
      have hh := (le_div_iff₀ hL).mp h
      unfold τ
      rw [abs_div,abs_of_pos hS,div_mul_eq_mul_div,div_le_one hS]
      exact hh
    have hf : ‖Complex.exp (smoothPerronPhase x y (smoothPerronLine a τ) -
        smoothPerronPhase x y (a:ℂ))‖ ≤ exp (-c*t^2) := by
      have H := norm_core_phase_factor hb ha hy τ hτ
      dsimp only at H
      change _ ≤ exp (-c*τ^2*V) at H
      rw [mul_assoc, hτV] at H
      exact H
    have hrat : ‖((a:ℂ)/smoothPerronLine a τ)‖≤1 := by
      have hm : a≤‖smoothPerronLine a τ‖ := by
        simpa only [core_line_re] using Complex.re_le_norm (smoothPerronLine a τ)
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha₀]
      exact (div_le_one (norm_pos_iff.mpr (core_line_ne ha₀ τ))).mpr hm
    change ‖Complex.exp _*((a:ℂ)/smoothPerronLine a τ)‖≤_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hrat).trans hf
  · rw [indicator_of_notMem ht,norm_zero]
    positivity

/-- Exact conversion between the central contour and the standardized
Gaussian integral. The factors are explicit for eventual model comparison. -/
theorem smoothPerronCentralStandardized_integral {x y : ℝ} (ha : 0<smoothSaddle x y)
    (hy : 2≤y) (hv : 0<smoothPerronRealVariance y (smoothSaddle x y)) :
    let a := smoothSaddle x y
    let V := smoothPerronRealVariance y a
    (∫ t, smoothPerronCentralStandardized x y t) =
      ((√V*2*π*a:ℝ):ℂ) /
        ((exp (a*log x)*friableRealZeta y a:ℝ):ℂ) *
          smoothPerronContour x y a (log y)⁻¹ := by
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let R := √V/log y
  let T := (log y)⁻¹
  let A := exp (a*log x)*friableRealZeta y a
  let f (τ : ℝ) := Complex.exp (smoothPerronLine a τ*(log x:ℂ))*
    smoothPerronEuler y (smoothPerronLine a τ)/smoothPerronLine a τ
  have hS := sqrt_pos.mpr hv
  have hL := log_pos (by linarith : 1<y)
  have hA : 0<A := mul_pos (exp_pos _) (friableRealZeta_pos y ha)
  have hAc : (A:ℂ)≠0 := by exact_mod_cast hA.ne'
  have hR : 0≤R := div_nonneg hS.le hL.le
  have hT : 0≤T := inv_nonneg.mpr hL.le
  have hc (t : ℝ) : smoothPerronCentralNormalized x y t = ((a:ℂ)/(A:ℂ))*f (t/√V) := by
    have ha' : 0<(a:ℂ).re := by simpa only [Complex.ofReal_re] using ha
    have hz : 0<(smoothPerronLine a (t/√V)).re := by rwa [core_line_re]
    change Complex.exp (smoothPerronPhase x y (smoothPerronLine a (t/√V))-
      smoothPerronPhase x y (a:ℂ))*((a:ℂ)/smoothPerronLine a (t/√V)) = _
    rw [Complex.exp_sub,smoothPerronPhase_exp x y hz,smoothPerronPhase_exp x y ha',
      smoothPerronEuler_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    unfold A f
    push_cast
    ring
  have hRT : R/√V=T := by
    unfold R T
    rw [div_div, mul_comm (log y),← div_div,div_self (sqrt_pos.mpr hv).ne',one_div]
  have hp : (π:ℂ)≠0 := by exact_mod_cast pi_pos.ne'
  unfold smoothPerronCentralStandardized smoothPerronContour
  change _ = _ * ((2*(π:ℂ))⁻¹*(∫ t in Icc (-T) T, f t))
  rw [integral_indicator measurableSet_Icc]
  simp_rw [hc]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (show -R≤R by linarith),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hS.ne',
    neg_div,hRT,Complex.real_smul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -T≤T by linarith)]
  change _ = ((√V*2*π*a:ℝ):ℂ)/(A:ℂ)*((2*(π:ℂ))⁻¹*(∫ t in -T..T, f t))
  push_cast
  field_simp
  ring

end
end Patience.Sharp
