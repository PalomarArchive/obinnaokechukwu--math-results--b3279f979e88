module
public import Patience.ButsonAnalyticDecay
public import Patience.ButsonAnalyticArch
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Fourier.Convolution

/-! # The beta evaluation of the source's threefold convolution

This is the convolution evaluation in Drappeau–Shao Proposition 8.2,
specialized to degree one and three factors. Fourier inversion and the
limit at the convolution point are separate from this evaluation. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set
open scoped Interval Convolution
noncomputable section

def smoothArchConv (f g : ℝ → ℂ) :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ] g

def smoothArchDouble (α : ℝ) : ℝ → ℂ :=
  smoothArchConv (smoothArchDensity α) (smoothArchDensity α)

def smoothArchTriple (α : ℝ) : ℝ → ℂ :=
  smoothArchConv (smoothArchDensity α) (smoothArchDouble α)

private theorem smoothArchBeta_rpow (s t : ℝ) {x : ℝ} (hx : 0<x) :
    (∫ v in Ioo (0:ℝ) x,
        (↑(v^(s-1) : ℝ) : ℂ) * (↑((x-v)^(t-1) : ℝ) : ℂ)) =
      (↑(x^(s+t-1) : ℝ) : ℂ) * Complex.betaIntegral (s:ℂ) (t:ℂ) := by
  have hz := Complex.betaIntegral_scaled (s:ℂ) (t:ℂ) hx
  rw [intervalIntegral.integral_of_le hx.le,← restrict_Ioo_eq_restrict_Ioc] at hz
  have es : (s:ℂ)-1 = ((s-1:ℝ):ℂ) := by push_cast; rfl
  have et : (t:ℂ)-1 = ((t-1:ℝ):ℂ) := by push_cast; rfl
  have est : (s:ℂ)+(t:ℂ)-1 = ((s+t-1:ℝ):ℂ) := by push_cast; rfl
  rw [est, ← Complex.ofReal_cpow hx.le, es, et] at hz
  rw [← hz]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro v hv
  change (↑(v^(s-1) : ℝ) : ℂ) * (↑((x-v)^(t-1) : ℝ):ℂ) =
    (v:ℂ)^((s-1:ℝ):ℂ)*((x:ℂ)-v)^((t-1:ℝ):ℂ)
  rw [Complex.ofReal_cpow hv.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hv.2.le),
    Complex.ofReal_sub x v]

theorem smoothArchDouble_of_mem {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (α : ℝ) :
    smoothArchDouble α x = (α:ℂ)^2 * (↑(x^(2*α-1) : ℝ) : ℂ) *
      Complex.betaIntegral (α:ℂ) (α:ℂ) := by
  unfold smoothArchDouble smoothArchConv MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hp : (∫ v : ℝ, smoothArchDensity α v * smoothArchDensity α (x-v)) =
      (α:ℂ)^2 * ∫ v in Ioo (0:ℝ) x,
        (↑(v^(α-1) : ℝ) : ℂ) * (↑((x-v)^(α-1) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with v
    unfold smoothArchDensity
    by_cases hv : v ∈ Ioo (0:ℝ) x
    · rw [indicator_of_mem hv,indicator_of_mem (show v ∈ Ioo (0:ℝ) 1 from
        ⟨hv.1,hv.2.trans_le hx.2⟩),indicator_of_mem (show x-v ∈ Ioo (0:ℝ) 1 from
        ⟨sub_pos.mpr hv.2,by linarith [hv.1,hx.2]⟩)]
      ring
    · rw [indicator_of_notMem hv]
      by_cases h : v ∈ Ioo (0:ℝ) 1
      · have hn : x-v ∉ Ioo (0:ℝ) 1 := fun ht => hv ⟨h.1,by linarith [ht.1]⟩
        rw [indicator_of_notMem hn,mul_zero]
      · rw [indicator_of_notMem h,zero_mul]
  rw [hp,smoothArchBeta_rpow α α hx.1]
  rw [show α+α-1=2*α-1 by ring]
  ring

theorem smoothArchTriple_at_one_eval {α : ℝ} (ha : 0<α) :
    smoothArchTriple α 1 = (threeSmoothArchGamma α : ℂ) := by
  unfold smoothArchTriple smoothArchConv MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hp : (∫ v : ℝ, smoothArchDensity α v * smoothArchDouble α (1-v)) =
      ((α:ℂ)^3 * Complex.betaIntegral (α:ℂ) (α:ℂ)) *
        (∫ v in Ioo (0:ℝ) 1,
          (↑(v^(α-1) : ℝ) : ℂ) * (↑((1-v)^(2*α-1) : ℝ) : ℂ)) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ Ioo (0:ℝ) 1
    · have hj : 1-v ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      rw [indicator_of_mem hv,smoothArchDouble_of_mem hj]
      unfold smoothArchDensity
      rw [indicator_of_mem hv]
      ring
    · rw [indicator_of_notMem hv]
      unfold smoothArchDensity
      rw [indicator_of_notMem hv,zero_mul]
  rw [hp,smoothArchBeta_rpow α (2*α) (by norm_num),Real.one_rpow,Complex.ofReal_one,one_mul]
  have ha' : 0 < (α:ℂ).re := by simpa using ha
  have ha2' : 0 < ((2*α:ℝ):ℂ).re := by simp; positivity
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha' ha',
    Complex.betaIntegral_eq_Gamma_mul_div _ _ ha' ha2']
  have he₁ : (α:ℂ)+(α:ℂ) = ((2*α:ℝ):ℂ) := by push_cast; ring
  have he₂ : (α:ℂ)+((2*α:ℝ):ℂ) = ((3*α:ℝ):ℂ) := by push_cast; ring
  rw [he₁,he₂]
  simp only [Complex.Gamma_ofReal]
  rw [threeSmoothArchGamma,Real.Gamma_add_one ha.ne']
  push_cast
  have hG₂ : (↑(Real.Gamma (2*α)) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG₃ : (↑(Real.Gamma (3*α)) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG₂,hG₃]

end
end Patience.Sharp
