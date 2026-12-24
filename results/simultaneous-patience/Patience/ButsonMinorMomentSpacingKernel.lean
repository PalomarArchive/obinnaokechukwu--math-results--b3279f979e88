module
public import Patience.ButsonMinorMomentDivisorFourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The base kernel in Harper's Harmonic Analysis Result 2, with its
actual cutoff, normalized circle measure and logarithmic L¹ mass. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory
noncomputable section

/-- The reciprocal-distance cutoff used before averaging over rational
translates in Harper's major-arc spacing lemma. -/
def momentSpacingBase (X Δ : ℝ) (x : UnitAddCircle) : ℝ :=
  if ‖x‖ ≤ Δ then (1+X*‖x‖)⁻¹ else 0

private theorem momentSpacingBase_nonneg {X Δ : ℝ} (hX : 0≤X) (x : UnitAddCircle) :
    0≤momentSpacingBase X Δ x := by
  unfold momentSpacingBase
  split <;> positivity

private theorem momentSpacingBase_integrable {X Δ : ℝ} (hX : 0≤X) :
    Integrable (fun x => (momentSpacingBase X Δ x:ℂ)) AddCircle.haarAddCircle := by
  have hc : Continuous (fun x : UnitAddCircle => (1+X*‖x‖)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have hcc : Continuous (fun x : UnitAddCircle => (((1+X*‖x‖)⁻¹:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp hc
  have hi := hcc.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hm : MeasurableSet {x : UnitAddCircle | ‖x‖ ≤ Δ} :=
    measurableSet_le continuous_norm.measurable measurable_const
  convert hi.indicator hm using 1
  ext x
  by_cases hx : ‖x‖ ≤ Δ <;> simp [momentSpacingBase,hx]

private theorem integral_inv_affine {X Δ : ℝ} (hX : 0<X) (hΔ : 0≤Δ) :
    (∫ x in 0..Δ, (1+X*x)⁻¹) = Real.log (1+X*Δ)/X := by
  have hc : ContinuousOn (fun x : ℝ => (1+X*x)⁻¹) (uIcc 0 Δ) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le hΔ] at hx
    have := hx.1
    positivity
  have hd (x : ℝ) (hx : x∈uIcc 0 Δ) :
      HasDerivAt (fun x : ℝ => Real.log (1+X*x)/X) ((1+X*x)⁻¹) x := by
    rw [uIcc_of_le hΔ] at hx
    have hx0 := hx.1
    have hpos : 0<1+X*x := by positivity
    have hlin : HasDerivAt (fun x : ℝ => 1+X*x) X x := by
      simpa using (((hasDerivAt_id x).const_mul X).const_add 1)
    convert (hlin.log hpos.ne').div_const X using 1
    field_simp [hpos.ne',hX.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

private theorem real_kernel_integral {X Δ : ℝ} (hX : 0<X) (hΔ : 0≤Δ)
    (hhalf : Δ≤1/2) :
    (∫ x in (-(1/2):ℝ)..(1/2), if |x|≤Δ then (1+X*|x|)⁻¹ else 0) =
      2*Real.log (1+X*Δ)/X := by
  let f (x : ℝ) : ℝ := if |x|≤Δ then (1+X*|x|)⁻¹ else 0
  have hc : Continuous (fun x : ℝ => (1+X*|x|)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    apply intervalIntegrable_iff.mpr
    have hh := intervalIntegrable_iff.mp (hc.intervalIntegrable (μ := volume) a b)
    have hm : MeasurableSet {x : ℝ | |x|≤Δ} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hEq : f = ({x : ℝ | |x|≤Δ}).indicator (fun x => (1+X*|x|)⁻¹) := rfl
    rw [hEq]
    exact hh.indicator hm
  have hpos : (∫ x in (0:ℝ)..(1/2), f x) = Real.log (1+X*Δ)/X := by
    rw [←integral_inv_affine hX hΔ,
      ←intervalIntegral.integral_indicator (show Δ∈Icc (0:ℝ) (1/2) from ⟨hΔ,hhalf⟩)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hx
    simp [f,abs_of_nonneg hx.1,Set.indicator]
  have hneg : (∫ x in (-(1/2):ℝ)..0, f x) = ∫ x in (0:ℝ)..(1/2), f x := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=(1/2:ℝ)) f).symm
  change (∫ x in (-(1/2):ℝ)..(1/2), f x) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi (-(1/2)) 0) (hi 0 (1/2)),
    hneg,hpos]
  ring

/-- Exact L¹ mass of the cutoff reciprocal-distance kernel on the
unit circle with Haar probability measure. -/
theorem momentSpacingBase_mass {X Δ : ℝ} (hX : 0<X) (hΔ : 0≤Δ) (hhalf : Δ≤1/2) :
    (∫ x : UnitAddCircle, ‖(momentSpacingBase X Δ x:ℂ)‖ ∂AddCircle.haarAddCircle) =
      2*Real.log (1+X*Δ)/X := by
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (momentSpacingBase_nonneg hX.le _)]
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  rw [←hvol,←UnitAddCircle.intervalIntegral_preimage (-(1/2):ℝ)
    (momentSpacingBase X Δ)]
  rw [show -(1/2:ℝ)+1=1/2 by norm_num, ←real_kernel_integral hX hΔ hhalf]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
  have hx' : |x|≤|(1:ℝ)|/2 := by
    rw [abs_one]
    exact abs_le.mpr hx
  unfold momentSpacingBase
  dsimp only
  rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 hx']

/-- The actual spacing kernel is the sum of all rational translates of
the cutoff reciprocal-distance kernel, with reciprocal denominators. -/
def momentSpacingKernel (Q : ℕ) (X Δ : ℝ) : UnitAddCircle → ℂ :=
  momentRationalTranslate Q (fun x => (momentSpacingBase X Δ x:ℂ))

/-- Harper's actual major-arc kernel has its Fourier coefficient
bounded by the truncated divisor count times the exact base mass. -/
theorem norm_fourierCoeff_momentSpacingKernel_le {X Δ : ℝ}
    (hX : 0<X) (hΔ : 0≤Δ) (hhalf : Δ≤1/2) (Q : ℕ) (n : ℤ) :
    ‖AddCircle.fourierCoeff (momentSpacingKernel Q X Δ) n‖ ≤
      ((momentDivisors Q n.natAbs).card:ℝ) * (2*Real.log (1+X*Δ)/X) := by
  rw [←momentSpacingBase_mass hX hΔ hhalf]
  exact norm_fourierCoeff_momentRationalTranslate_le (momentSpacingBase_integrable hX.le) Q n

end
end Patience.Sharp
