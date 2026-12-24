module
public import Patience.ButsonAnalyticBeta
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Pointwise inversion for the degree-one three-summand singular integral -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Filter Real
open scoped Interval FourierTransform Convolution Topology ENNReal
noncomputable section

private theorem smoothArchDensity_measurable (α : ℝ) :
    Measurable (smoothArchDensity α) :=
  (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _))).indicator
    measurableSet_Ioo

private theorem arch_rpow_integrableOn {s : ℝ} (hs : -1<s) :
    IntegrableOn (fun t : ℝ => t^s) (Ioo 0 1) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hs
  rw [intervalIntegrable_iff, uIoc_of_le (zero_le_one' ℝ), IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at hi
  exact hi

private theorem archDensity_norm_pow_eq (α : ℝ) (n : ℕ) (hn : n≠0) :
    (fun t : ℝ => ‖smoothArchDensity α t‖^n) =
      (Ioo (0:ℝ) 1).indicator (fun t => |α|^n*t^((α-1)*(n:ℝ))) := by
  funext t
  unfold smoothArchDensity
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht,indicator_of_mem ht,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg ht.1.le _),mul_pow,
      ← rpow_natCast (t^(α-1)) n,← rpow_mul ht.1.le]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,norm_zero,zero_pow hn]

theorem smoothArchDensity_integrable {α : ℝ} (ha : 0<α) :
    Integrable (smoothArchDensity α) := by
  rw [← integrable_norm_iff (smoothArchDensity_measurable α).aestronglyMeasurable]
  have h := archDensity_norm_pow_eq α 1 one_ne_zero
  simp only [pow_one,Nat.cast_one,mul_one] at h
  rw [h,integrable_indicator_iff measurableSet_Ioo]
  exact (arch_rpow_integrableOn (by linarith : -1<α-1)).const_mul _

private theorem smoothArchDensity_memLp_two {α : ℝ} (ha : 1/2<α) :
    MemLp (smoothArchDensity α) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (smoothArchDensity_measurable α).aestronglyMeasurable,
    archDensity_norm_pow_eq α 2 (by decide),integrable_indicator_iff measurableSet_Ioo]
  apply Integrable.const_mul
  apply arch_rpow_integrableOn
  norm_num
  linarith

private theorem real_volume_negInvariant : (volume : Measure ℝ).IsNegInvariant := by
  constructor
  change Measure.map (Neg.neg : ℝ → ℝ) volume=volume
  simp

private theorem smoothArchDouble_bounded {α : ℝ} (ha : 1/2<α) :
    ∃ C : ℝ, ∀ x, ‖smoothArchDouble α x‖ ≤ C := by
  let : (volume : Measure ℝ).IsNegInvariant := real_volume_negInvariant
  let f := smoothArchDensity α
  let L := ContinuousLinearMap.mul ℂ ℂ
  let C := ‖L‖ₑ * eLpNorm f 2 volume * eLpNorm f 2 volume
  have hf := smoothArchDensity_memLp_two ha
  have hC : C≠⊤ := by
    dsimp [C]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top) hf.eLpNorm_ne_top
  refine ⟨C.toReal,?_⟩
  intro x
  have h := eNorm_convolution_le (p:=2) (q:=2) L hf.aestronglyMeasurable hf.aestronglyMeasurable x
  exact ENNReal.toReal_mono hC h

private theorem smoothArchDouble_measurable (α : ℝ) :
    Measurable (smoothArchDouble α) := by
  unfold smoothArchDouble smoothArchConv MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hm := smoothArchDensity_measurable α
  have h : Measurable (fun z : ℝ × ℝ => smoothArchDensity α z.2 *
      smoothArchDensity α (z.1-z.2)) := (hm.comp measurable_snd).mul
    (hm.comp (measurable_fst.sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Continuity at the required point, using the local beta law on the
interior of the support and the generic Hölder convolution bound. -/
theorem smoothArchTriple_continuousAt_one {α : ℝ} (ha : 1/2<α) :
    ContinuousAt (smoothArchTriple α) 1 := by
  obtain ⟨C,hC⟩ := smoothArchDouble_bounded ha
  unfold smoothArchTriple smoothArchConv MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  apply continuousAt_of_dominated (bound:=fun t => C*‖smoothArchDensity α t‖)
  · exact Filter.Eventually.of_forall fun x =>
      ((smoothArchDensity_measurable α).mul
        ((smoothArchDouble_measurable α).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun t => by
      rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC (x-t)) (norm_nonneg _)
  · exact (smoothArchDensity_integrable (show 0<α by linarith)).norm.const_mul C
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t∈Ioo (0:ℝ) 1
    · apply continuousAt_const.mul
      have hx : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have he : ∀ᶠ x : ℝ in 𝓝 1, x-t ∈ Ioo (0:ℝ) 1 :=
        (continuousAt_id.sub continuousAt_const : ContinuousAt (fun x : ℝ => x-t) 1)
          (Ioo_mem_nhds hx.1 hx.2)
      let g (x : ℝ) := (α:ℂ)^2 * (↑((x-t)^(2*α-1) : ℝ) : ℂ) *
        Complex.betaIntegral (α:ℂ) (α:ℂ)
      have hc : ContinuousAt g 1 := by
        have hw : ContinuousAt (fun x : ℝ => (x-t)^(2*α-1)) 1 :=
          (continuousAt_id.sub continuousAt_const).rpow_const (.inl hx.1.ne')
        exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hw)).mul
          continuousAt_const
      have ht' : (fun x => smoothArchDouble α (x-t)) =ᶠ[𝓝 (1:ℝ)] g :=
        he.mono fun _ hx => smoothArchDouble_of_mem ⟨hx.1,hx.2.le⟩ α
      exact hc.congr ht'.symm
    · have hz : smoothArchDensity α t=0 := indicator_of_notMem ht _
      simp only [hz,zero_mul]
      exact continuousAt_const

theorem smoothArch_singular_eq_gamma {α : ℝ} (ha : 2/3<α) (hb : α≤1) :
    (∫ l : ℝ, smoothArchWave α l ^3 * smoothArchAngular (-2*Real.pi*l) 1) =
      (threeSmoothArchGamma α : ℂ) := by
  have ha' : 0<α := by linarith
  have hi := smoothArchDensity_integrable ha'
  have hdi := hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi
  have hti := hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hdi
  have hFourier (l : ℝ) : 𝓕 (smoothArchTriple α) l = (𝓕 (smoothArchDensity α) l)^3 := by
    unfold smoothArchTriple smoothArchDouble smoothArchConv
    rw [Real.fourier_mul_convolution_eq hi hdi,Real.fourier_mul_convolution_eq hi hi]
    ring
  have ho : Integrable (𝓕 (smoothArchTriple α)) := by
    rw [show 𝓕 (smoothArchTriple α) = (fun l => (𝓕 (smoothArchDensity α) l)^3) from funext hFourier]
    exact smoothArchDensity_fourier_cube_integrable (by linarith) hb
  have hx : 𝓕⁻ (𝓕 (smoothArchTriple α)) (1:ℝ) = smoothArchTriple α 1 :=
    hti.fourierInv_fourier_eq ho (smoothArchTriple_continuousAt_one (by linarith))
  rw [smoothArchTriple_at_one_eval ha'] at hx
  -- The source wave uses the opposite Fourier sign. Inversion at one
  -- is written as the forward transform of that wave at one.
  rw [Real.fourierInv_eq_fourier_comp_neg] at hx
  rw [← hx, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with l
  simp only [hFourier, ← smoothArchWave_eq_fourier,smul_eq_mul]
  unfold smoothArchAngular
  rw [mul_comm ((smoothArchWave α l)^3)]
  congr 2
  push_cast
  ring

end
end Patience.Sharp
