module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-! # The degree-one truncated wave and its integration-by-parts identity

The wave in Drappeau–Shao (2.3) is written with angular frequency
`u = 2πλ`. The subtracted primitive in the cited Drappeau Lemma 2.4
vanishes at zero; the identity below is on a closed truncation away
from zero. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Real
open scoped Interval FourierTransform
noncomputable section

def smoothArchAngular (u t : ℝ) : ℂ := Complex.exp (Complex.I * (u:ℂ) * t)

def smoothArchWave (α l : ℝ) : ℂ :=
  α * ∫ t : ℝ in (0:ℝ)..1, (↑(t^(α-1) : ℝ) : ℂ) * smoothArchAngular (2*Real.pi*l) t

def smoothArchPrimitive (u t : ℝ) : ℂ :=
  (smoothArchAngular u t-1)/(Complex.I*(u:ℂ))

theorem norm_smoothArchAngular (u t : ℝ) : ‖smoothArchAngular u t‖ = 1 := by
  unfold smoothArchAngular
  rw [mul_assoc, ← Complex.ofReal_mul]
  exact Complex.norm_exp_I_mul_ofReal _

theorem norm_smoothArchAngular_sub_one_le (u t : ℝ) :
    ‖smoothArchAngular u t-1‖ ≤ |u| * |t| := by
  unfold smoothArchAngular
  rw [mul_assoc, ← Complex.ofReal_mul, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem norm_smoothArchPrimitive_le (u t : ℝ) :
    ‖smoothArchPrimitive u t‖ ≤ 2/|u| := by
  have h := norm_sub_le (smoothArchAngular u t) 1
  rw [norm_smoothArchAngular,norm_one] at h
  simpa [smoothArchPrimitive, norm_div, norm_mul, Complex.norm_real, one_add_one_eq_two] using
    (div_le_div_of_nonneg_right h (abs_nonneg u))

private theorem smoothArchPrimitive_hasDerivAt {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    HasDerivAt (smoothArchPrimitive u) (smoothArchAngular u t) t := by
  let c := Complex.I*(u:ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hu)
  have he : HasDerivAt (fun x : ℂ => Complex.exp (c*x)) (Complex.exp (c*t)*c) (t:ℂ) := by
    have hlin : HasDerivAt (fun x : ℂ => c*x) c (t:ℂ) := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul c)
    exact (Complex.hasDerivAt_exp _).comp _ hlin
  have hv := (he.comp_ofReal.sub_const 1).div_const c
  rw [mul_div_cancel_right₀ _ hc] at hv
  exact hv

/-- The exact integration by parts in Drappeau Lemma 2.4 on a
positive-endpoint truncation, retaining the subtracted primitive. -/
theorem smoothArch_ibp_truncated {u a b : ℝ} (hu : u ≠ 0) (ha : 0<a) (hab : a≤b) (α : ℝ) :
    (∫ t : ℝ in a..b, (↑(t^(α-1) : ℝ) : ℂ) * smoothArchAngular u t) =
      (↑(b^(α-1) : ℝ) : ℂ) * smoothArchPrimitive u b -
      (↑(a^(α-1) : ℝ) : ℂ) * smoothArchPrimitive u a -
      ∫ t : ℝ in a..b, (↑((α-1)*t^(α-2) : ℝ) : ℂ) * smoothArchPrimitive u t := by
  have hp (t : ℝ) (ht : t ∈ [[a,b]]) : 0<t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
  · intro t ht
    have h := (Real.hasDerivAt_rpow_const (x:=t) (p:=α-1) (.inl (hp t ht).ne')).ofReal_comp
    simpa only [show α-1-1=α-2 by ring] using h
  · intro t _
    exact smoothArchPrimitive_hasDerivAt hu t
  · have h : ContinuousOn (fun t : ℝ => t^(α-2)) [[a,b]] :=
      continuousOn_id.rpow_const (fun t ht => .inl (hp t ht).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul h)).intervalIntegrable
  · unfold smoothArchAngular
    exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (Complex.I * (u:ℂ) * t))).intervalIntegrable a b

private theorem archWeight_integrable {α b : ℝ} (hα : 0<α) :
    IntervalIntegrable (fun t : ℝ => t^(α-1)) volume 0 b :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

private theorem archWave_integrable {α b : ℝ} (hα : 0<α) (hb : 0≤b) (u : ℝ) :
    IntervalIntegrable (fun t : ℝ => (↑(t^(α-1) : ℝ) : ℂ)*smoothArchAngular u t)
      volume 0 b := by
  have hi := archWeight_integrable (b:=b) hα
  rw [intervalIntegrable_iff, uIoc_of_le hb] at hi ⊢
  apply hi.mono'
  · have h : Measurable (fun t : ℝ => t^(α-1)) := measurable_id.pow_const _
    exact (Complex.continuous_ofReal.measurable.comp h |>.mul
      (by unfold smoothArchAngular; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    simp [norm_smoothArchAngular, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]

theorem smoothArch_integral_near_bound {α b : ℝ} (hα : 0<α) (hb : 0≤b) (u : ℝ) :
    ‖∫ t : ℝ in (0:ℝ)..b, (↑(t^(α-1) : ℝ) : ℂ)*smoothArchAngular u t‖ ≤ b^α/α := by
  apply (intervalIntegral.norm_integral_le_integral_norm hb).trans
  have hident : (∫ t : ℝ in (0:ℝ)..b, ‖(↑(t^(α-1) : ℝ) : ℂ)*smoothArchAngular u t‖)
      = ∫ t : ℝ in (0:ℝ)..b, t^(α-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    simp [norm_smoothArchAngular,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg ht.1 _)]
  rw [hident,integral_rpow (.inl (by linarith : -1<α-1))]
  simp [zero_rpow hα.ne']

theorem smoothArchWave_norm_le_one {α : ℝ} (hα : 0<α) (l : ℝ) :
    ‖smoothArchWave α l‖ ≤ 1 := by
  rw [smoothArchWave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα]
  have h := mul_le_mul_of_nonneg_left
    (smoothArch_integral_near_bound hα (zero_le_one' ℝ) (2*Real.pi*l)) hα.le
  simpa [div_eq_mul_inv, hα.ne'] using h

/-- The large-`t` side of the published split. Integration by parts
uses the regularized primitive and the integrated weight derivative. -/
theorem smoothArch_integral_tail_bound {α u a : ℝ} (hu : u≠0) (ha : 0<a)
    (ha1 : a≤1) (hα : α≤1) :
    ‖∫ t : ℝ in a..1, (↑(t^(α-1) : ℝ) : ℂ) * smoothArchAngular u t‖ ≤
      (4/|u|)*a^(α-1) := by
  have hscale : 0≤2/|u| := by positivity
  let F (t : ℝ) : ℂ := (↑((α-1)*t^(α-2) : ℝ) : ℂ) * smoothArchPrimitive u t
  let G (t : ℝ) : ℝ := (2/|u|)*((1-α)*t^(α-2))
  have hp (t : ℝ) (ht : t ∈ [[a,1]]) : 0<t := by
    rw [uIcc_of_le ha1] at ht
    exact ha.trans_le ht.1
  have hcont : ContinuousOn (fun t : ℝ => t^(α-2)) [[a,1]] :=
    continuousOn_id.rpow_const (fun t ht => .inl (hp t ht).ne')
  have hf : IntervalIntegrable F volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold F
    apply (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hcont)).mul
    unfold smoothArchPrimitive smoothArchAngular
    fun_prop
  have hg : IntervalIntegrable G volume a 1 :=
    (continuousOn_const.mul (continuousOn_const.mul hcont)).intervalIntegrable
  have he : (∫ t : ℝ in a..1, G t) = (2/|u|)*(a^(α-1)-1) := by
    by_cases h : α=1
    · simp [G,h]
    · have hz : (0:ℝ) ∉ [[a,1]] := fun ht => (lt_irrefl 0) (hp 0 ht)
      have hα' : α-2+1 = α-1 := by ring
      unfold G
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        integral_rpow (.inr ⟨by intro hn; apply h; linarith, hz⟩),hα',one_rpow]
      congr 1
      field_simp [sub_ne_zero.mpr h]
      ring
  have hfB : ‖∫ t : ℝ in a..1, F t‖ ≤ (2/|u|)*(a^(α-1)-1) := by
    rw [← he]
    refine (intervalIntegral.norm_integral_le_integral_norm ha1).trans
      (intervalIntegral.integral_mono_on ha1 hf.norm hg ?_)
    intro t ht
    have ht0 := ha.trans_le ht.1
    have hnon := rpow_nonneg ht0.le (α-2)
    have hα' : |α-1| = 1-α := by rw [abs_of_nonpos (by linarith)]; ring
    unfold F G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,hα',abs_of_nonneg hnon]
    rw [mul_comm (2/|u|)]
    exact mul_le_mul_of_nonneg_left (norm_smoothArchPrimitive_le u t)
      (mul_nonneg (by linarith) hnon)
  have h1 : ‖(↑((1:ℝ)^(α-1) : ℝ) : ℂ) * smoothArchPrimitive u 1‖ ≤ 2/|u| := by
    simpa using norm_smoothArchPrimitive_le u 1
  have h2 : ‖(↑(a^(α-1) : ℝ) : ℂ) * smoothArchPrimitive u a‖ ≤ (2/|u|)*a^(α-1) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg ha.le _),mul_comm (2/|u|)]
    exact mul_le_mul_of_nonneg_left (norm_smoothArchPrimitive_le u a) (rpow_nonneg ha.le _)
  rw [smoothArch_ibp_truncated hu ha ha1]
  change ‖_ - _ - ∫ t in a..1, F t‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hfB).trans ?_)
  ring_nf
  exact le_rfl

/-- Drappeau–Shao, Lemma 4.1 with k=1 and j=0 on the real
saddle-parameter range. The published split is at `1/|l|`; on the
far interval integration by parts retains the regularized primitive. -/
theorem smoothArchWave_decay {α : ℝ} (hα : 0<α) (hα1 : α≤1) (l : ℝ) :
    ‖smoothArchWave α l‖ ≤ 10*(1+|l|)^(-α) := by
  let r := |l|
  have hr0 : 0≤r := abs_nonneg _
  have hα0 : -α≤0 := by linarith
  by_cases hr : 1≤r
  · have hrp : 0<r := zero_lt_one.trans_le hr
    let a := r⁻¹
    let u := 2*Real.pi*l
    have ha : 0<a := inv_pos.mpr hrp
    have ha1 : a≤1 := inv_le_one_of_one_le₀ hr
    have huR : r≤|u| := by
      have hpi : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
      dsimp [u]
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
      simpa [r] using mul_le_mul_of_nonneg_right hpi hr0
    have hu : u≠0 := abs_pos.mp (hrp.trans_le huR)
    have hW := intervalIntegral.integral_add_adjacent_intervals
      (archWave_integrable hα ha.le u)
      ((archWave_integrable (b:=1) hα zero_le_one u).mono (c:=a) (d:=1)
        (by simpa [uIcc_of_le ha1,uIcc_of_le (zero_le_one' ℝ)] using
          (Icc_subset_Icc_left ha.le : Icc a (1:ℝ) ⊆ Icc 0 1)) le_rfl)
    have hnear := smoothArch_integral_near_bound hα ha.le u
    have hfar := smoothArch_integral_tail_bound hu ha ha1 hα1
    have hW' : ‖smoothArchWave α l‖ ≤ α*(a^α/α + (4/|u|)*a^(α-1)) := by
      change ‖(α:ℂ) * ∫ t : ℝ in (0:ℝ)..1, (↑(t^(α-1) : ℝ) : ℂ) *
          smoothArchAngular u t‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα,← hW]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hnear hfar)) hα.le
    have hposA : 0≤a^(α-1) := rpow_nonneg ha.le _
    have htail : (4/|u|)*a^(α-1)≤4*a^α := by
      calc
        _ ≤ (4/r)*a^(α-1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hrp huR) hposA
        _ = 4*a^α := by
          rw [show 4/r = 4*a by rfl, mul_assoc, mul_comm a, ← rpow_add_one ha.ne']
          congr 2
          ring
    have hlarge : ‖smoothArchWave α l‖ ≤ 5*a^α := by
      calc
        _ ≤ α*(a^α/α+4*a^α) := hW'.trans
          (mul_le_mul_of_nonneg_left (add_le_add_right htail _) hα.le)
        _ = a^α+4*α*a^α := by field_simp
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hα1) (rpow_nonneg ha.le α)]
    have he : a^α = r^(-α) := by
      dsimp [a]
      rw [Real.inv_rpow hr0,rpow_neg hr0]
    have htwo : (2:ℝ)^α≤2 := by
      simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hα1
    have hcomp : r^(-α)≤2*(1+r)^(-α) := by
      have ht : (2*r)^α ≥ (1+r)^α := rpow_le_rpow (by positivity) (by linarith) hα.le
      rw [mul_rpow (by norm_num : (0:ℝ)≤2) hr0] at ht
      have hp := ht.trans (mul_le_mul_of_nonneg_right htwo (rpow_nonneg hr0 α))
      rw [rpow_neg hr0,rpow_neg (by positivity)]
      have h1 : 0<r^α := rpow_pos_of_pos hrp _
      have h2 : 0<(1+r)^α := rpow_pos_of_pos (by positivity) _
      rw [← one_div,← one_div,← mul_div_assoc,div_le_div_iff₀ h1 h2,one_mul,mul_one]
      exact hp
    rw [he] at hlarge
    exact hlarge.trans (by linarith)
  · have hpow : (1+r)^α ≤ 2 := by
      calc _ ≤ (2:ℝ)^α := rpow_le_rpow (by positivity) (by linarith) hα.le
           _ ≤ 2 := by simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hα1
    apply (smoothArchWave_norm_le_one hα l).trans
    change 1≤10*(1+r)^(-α)
    rw [rpow_neg (by positivity), ← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos (by positivity) _),one_mul]
    linarith

theorem measurable_smoothArchWave (α : ℝ) : Measurable (smoothArchWave α) := by
  unfold smoothArchWave
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  apply Measurable.const_mul
  have hm : Measurable (fun q : ℝ × ℝ =>
      (↑(q.2^(α-1) : ℝ) : ℂ)*smoothArchAngular (2*Real.pi*q.1) q.2) := by
    apply Measurable.mul
    · exact Complex.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)
    · unfold smoothArchAngular
      fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 1))).measurable

/-- Absolute integrability of the actual cubic wave used in (8.1).
The decay requires `α≤1`; the integrable exponent is `3α>1`. -/
theorem smoothArchWave_cube_integrable {α : ℝ} (hα : 1/3<α) (hα1 : α≤1) :
    Integrable (fun l : ℝ => (smoothArchWave α l)^3) := by
  have hi := (integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=3*α)
    (by simp; linarith)).const_mul (1000:ℝ)
  apply hi.mono' ((measurable_smoothArchWave α).pow_const 3).aestronglyMeasurable
  filter_upwards with l
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (smoothArchWave_decay (by linarith) hα1 l) 3).trans_eq ?_
  rw [mul_pow,← rpow_natCast ((1+|l|)^(-α)) 3, ← rpow_mul (by positivity), Real.norm_eq_abs]
  norm_num
  congr 1
  ring

/-- Definition 8.1's truncated source density (k = 1). -/
def smoothArchDensity (α : ℝ) : ℝ → ℂ :=
  (Ioo (0:ℝ) 1).indicator (fun t => (α:ℂ)*(↑(t^(α-1) : ℝ) : ℂ))

theorem smoothArchWave_eq_fourier (α l : ℝ) :
    smoothArchWave α l = 𝓕 (smoothArchDensity α) (-l) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold smoothArchWave smoothArchDensity
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
    ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul]
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    unfold smoothArchAngular
    have he : Complex.I * ((2*π*l:ℝ):ℂ) * t =
        ((-2*π*t*(-l):ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [he]
    ring
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,mul_zero]

theorem smoothArchDensity_fourier_cube_integrable {α : ℝ} (ha : 1/3<α) (ha1 : α≤1) :
    Integrable (fun l : ℝ => (𝓕 (smoothArchDensity α) l)^3) := by
  have he : (fun l : ℝ => (𝓕 (smoothArchDensity α) l)^3) =
      (fun l : ℝ => (smoothArchWave α l)^3) ∘ Neg.neg := by
    funext l
    simp [smoothArchWave_eq_fourier]
  rw [he]
  have hn := ((measurable_smoothArchWave α).pow_const 3).comp
    (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  have hi := (integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=3*α)
    (by simp; linarith)).const_mul (1000:ℝ)
  apply hi.mono' hn.aestronglyMeasurable
  filter_upwards with l
  simp only [Function.comp_apply,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (smoothArchWave_decay (by linarith) ha1 (-l)) 3).trans_eq ?_
  rw [abs_neg,mul_pow,← rpow_natCast ((1+|l|)^(-α)) 3, ← rpow_mul (by positivity), Real.norm_eq_abs]
  norm_num
  congr 1
  ring

/-- The oscillatory integrand of (8.1) is absolutely integrable in the
three-summand degree-one parameter range. This does not evaluate it. -/
theorem smoothArch_singular_integrable {α : ℝ} (ha : 1/3<α) (ha1 : α≤1) :
    Integrable (fun l : ℝ => smoothArchWave α l ^ 3 * smoothArchAngular (-2*Real.pi*l) 1) := by
  apply (smoothArchWave_cube_integrable ha ha1).norm.mono'
  · exact ((measurable_smoothArchWave α).pow_const 3 |>.mul
      (by unfold smoothArchAngular; fun_prop)).aestronglyMeasurable
  · filter_upwards with l
    simp only [norm_mul,norm_smoothArchAngular,mul_one]
    exact le_rfl

end
end Patience.Sharp
