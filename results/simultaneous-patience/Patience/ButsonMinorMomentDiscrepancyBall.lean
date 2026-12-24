module
public import Patience.ButsonMinorMomentSpacingBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Fourier coefficients of actual circle intervals for the elementary
Erdős–Turán localization step. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory Real
noncomputable section

/-- Characteristic function of the circle ball centered at zero. -/
def momentArcIndicator (δ : ℝ) : UnitAddCircle → ℂ :=
  (Metric.closedBall (0:UnitAddCircle) δ).indicator (fun _ => 1)

/-- An exact circle Fourier coefficient is the interval integral
over a genuine real lift of the ball. -/
theorem momentArcIndicator_fourier_integral {δ : ℝ} (hδ : 0≤δ) (hh : δ≤1/2)
    (n : ℤ) :
    AddCircle.fourierCoeff (momentArcIndicator δ) n =
      ∫ x in -δ..δ, Complex.exp ((2*π*Complex.I*(-n:ℤ)) * (x:ℂ)) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  rw [AddCircle.fourierCoeff,←hvol,←UnitAddCircle.integral_preimage (-(1/2):ℝ)]
  rw [show -(1/2:ℝ)+1=1/2 by norm_num,
    intervalIntegral.integral_of_le (by linarith)]
  let f (x : ℝ) := Complex.exp ((2*π*Complex.I*(-n:ℤ)) * (x:ℂ))
  have he : (∫ x in Icc (-(1/2):ℝ) (1/2),
      AddCircle.fourier (-n) (x:UnitAddCircle) • momentArcIndicator δ x) =
      ∫ x in Icc (-(1/2):ℝ) (1/2), (Icc (-δ) δ).indicator f x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx' : |x|≤|(1:ℝ)|/2 := by
      rw [abs_one]
      exact abs_le.mpr ⟨hx.1,hx.2⟩
    have hdist := (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 hx'
    have hmem : (x:UnitAddCircle)∈Metric.closedBall 0 δ ↔ x∈Icc (-δ) δ := by
      rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,hdist,abs_le]
      rfl
    by_cases h : x∈Icc (-δ) δ
    · simp only [momentArcIndicator,indicator_of_mem h,indicator_of_mem (hmem.mpr h),
        smul_eq_mul,mul_one,AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,f]
    · simp only [momentArcIndicator,indicator_of_notMem h,indicator_of_notMem
        (fun h' => h (hmem.mp h')),smul_zero]
  rw [←integral_Icc_eq_integral_Ioc (μ:=volume),he,integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hs : Icc (-δ) δ ⊆ Icc (-(1/2):ℝ) (1/2) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [inter_eq_left.mpr hs,integral_Icc_eq_integral_Ioc]

/-- Fourier decay at each nonzero frequency of the actual circle
indicator. -/
theorem momentArcIndicator_fourier_norm_le {δ : ℝ} (hδ : 0≤δ) (hh : δ≤1/2)
    {n : ℤ} (hn : n≠0) :
    ‖AddCircle.fourierCoeff (momentArcIndicator δ) n‖ ≤ (1:ℝ)/(π*|n|) := by
  rw [momentArcIndicator_fourier_integral hδ hh]
  let c : ℂ := 2*π*Complex.I*(-n:ℤ)
  have hc : c≠0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast neg_ne_zero.mpr hn)
  rw [integral_exp_mul_complex hc,norm_div]
  have hExp (x : ℝ) : ‖Complex.exp (c*(x:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hc' : (c*(x:ℂ)).re=0 := by dsimp [c]; simp [Complex.mul_re,Complex.mul_im]
    rw [hc',Real.exp_zero]
  have hden : ‖c‖=2*π*|n| := by
    dsimp [c]
    simp [Real.norm_eq_abs, abs_of_pos pi_pos]
  rw [hden]
  have hnum := (norm_sub_le (Complex.exp (c*(δ:ℂ))) (Complex.exp (c*(-δ:ℝ)))).trans_eq
    (by rw [hExp,hExp,one_add_one_eq_two])
  calc
    _ ≤ 2/(2*π*|n|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by ring


/-- The zero coefficient equals the actual arc mass. -/
theorem momentArcIndicator_fourier_zero {δ : ℝ} (hδ : 0≤δ) (hh : δ≤1/2) :
    AddCircle.fourierCoeff (momentArcIndicator δ) 0 = ((2*δ:ℝ):ℂ) := by
  rw [momentArcIndicator_fourier_integral hδ hh]
  simp [two_mul]

/-- The characteristic function is integrable in Haar probability. -/
theorem momentArcIndicator_integrable (δ : ℝ) :
    Integrable (momentArcIndicator δ) AddCircle.haarAddCircle :=
  (integrable_const (1:ℂ)).indicator Metric.isClosed_closedBall.measurableSet

end
end Patience.Sharp
