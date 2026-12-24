module
public import Patience.ButsonMajorTZSchwartzParseval
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A compact smooth specializing kernel for Ramaré's generic proof

Only absolute constants are needed for the fixed-character source
specialization. This uses Ramaré §6.1 directly with a compact smooth
kernel instead of the optimized discontinuous box kernel of §6.3. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex MeasureTheory Set
open scoped FourierTransform
noncomputable section

def gallagherBump (δ : ℝ) (hδ : 0<δ) : ContDiffBump (0:ℝ) :=
  ⟨δ/2,δ,by positivity,by linarith⟩

/-- Smooth plateau on `[-δ/2,δ/2]`, supported on `(-δ,δ)`. -/
def smoothGallagherKernel (δ : ℝ) (hδ : 0<δ) : SchwartzMap ℝ ℂ :=
  (HasCompactSupport.comp_left (gallagherBump δ hδ).hasCompactSupport
    (g:=Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (gallagherBump δ hδ).contDiff)

private theorem gallagherKernel_eval {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    smoothGallagherKernel δ hδ x=((gallagherBump δ hδ x:ℝ):ℂ) := rfl

theorem smoothGallagherKernel_zero_of_le_abs {δ : ℝ} (hδ : 0<δ) {x : ℝ}
    (hx : δ≤|x|) : smoothGallagherKernel δ hδ x=0 := by
  rw [gallagherKernel_eval,Complex.ofReal_eq_zero]
  apply (gallagherBump δ hδ).zero_of_le_dist
  simpa [gallagherBump,Real.dist_eq] using hx

theorem smoothGallagherKernel_norm_le_one {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    ‖smoothGallagherKernel δ hδ x‖≤1 := by
  rw [gallagherKernel_eval,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gallagherBump δ hδ).nonneg]
  exact (gallagherBump δ hδ).le_one

theorem smoothGallagherKernel_norm_sq_integral {δ : ℝ} (hδ : 0<δ) :
    (∫ x : ℝ, ‖smoothGallagherKernel δ hδ x‖^2) ≤ 2*δ := by
  let F := smoothGallagherKernel δ hδ
  have hf : Integrable (fun x : ℝ => ‖F x‖^2) := by
    refine F.integrable.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have hx := smoothGallagherKernel_norm_le_one hδ x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (norm_nonneg (F x)) (sub_nonneg.mpr hx)]
  let G := (Icc (-δ) δ).indicator (fun _ : ℝ => (1:ℝ))
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hI : (∫ x : ℝ,G x)=2*δ := by
    unfold G
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_one,
      Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← hI]
  apply integral_mono hf hG
  intro x
  by_cases hx : x∈Icc (-δ) δ
  · change ‖F x‖^2≤(Icc (-δ) δ).indicator _ x
    rw [indicator_of_mem hx]
    exact pow_le_one₀ (norm_nonneg _) (smoothGallagherKernel_norm_le_one hδ _)
  · have ha : δ≤|x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    change ‖F x‖^2≤(Icc (-δ) δ).indicator _ x
    rw [indicator_of_notMem hx]
    simp [F,smoothGallagherKernel_zero_of_le_abs hδ ha]

/-- The Fourier transform is at least `δ/2` on frequencies for
which `2πδ|t|≤1`; this follows from its actual positive real part. -/
theorem smoothGallagherKernel_fourier_lower {δ t : ℝ} (hδ : 0<δ)
    (ht : 2*Real.pi*δ*|t|≤1) : δ/2≤‖(𝓕 (smoothGallagherKernel δ hδ)) t‖ := by
  let F := smoothGallagherKernel δ hδ
  let b := gallagherBump δ hδ
  let phase (x : ℝ) := -2*Real.pi*x*t
  let f (x : ℝ) := Real.cos (phase x)*b x
  have hExp : Integrable (fun x : ℝ => Complex.exp ((phase x:ℂ)*Complex.I) • F x) := by
    apply F.integrable.norm.mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [norm_smul,Complex.norm_exp]
    simp [Complex.mul_re]
  have hRe : ((𝓕 F) t).re=∫ x : ℝ,f x := by
    change (𝓕 (F : ℝ→ℂ) t).re=∫ x : ℝ,f x
    rw [Real.fourier_real_eq_integral_exp_smul]
    change (∫ x : ℝ, Complex.exp ((phase x:ℂ)*Complex.I) • F x).re=_
    have hh := integral_re hExp
    simp only [RCLike.re_eq_complex_re] at hh
    rw [← hh]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (Complex.exp ((phase x:ℂ)*Complex.I)*(F x)).re=_
    rw [show F x=(b x:ℂ) from rfl,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp [f]
  have hFi : Integrable f := by
    have h := hExp.re
    apply h.congr
    apply ae_of_all
    intro x
    change (Complex.exp ((phase x:ℂ)*Complex.I)*(F x)).re=_
    rw [show F x=(b x:ℂ) from rfl,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp [f]
  let G := (Icc (-δ/2) (δ/2)).indicator (fun _ : ℝ => (1/2:ℝ))
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hGoal : (∫ x : ℝ,G x)≤∫ x : ℝ,f x := by
    apply integral_mono hG hFi
    intro x
    have hCos (hx : |x|≤δ) : 1/2≤Real.cos (phase x) := by
      have hPh : |phase x|≤1 := by
        unfold phase
        rw [abs_mul,abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0),
          abs_of_pos Real.pi_pos,neg_neg]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (by positivity : 0≤(2:ℝ)*Real.pi)) (abs_nonneg t)).trans ht
      have hSq : |phase x|^2≤1 := pow_le_one₀ (abs_nonneg _) hPh
      rw [sq_abs] at hSq
      linarith [Real.one_sub_sq_div_two_le_cos (x:=phase x)]
    have hPos : 0≤f x := by
      by_cases hx : |x|≤δ
      · exact mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (hCos hx)) b.nonneg
      · have hz : b x=0 := b.zero_of_le_dist (by simpa [b,gallagherBump,Real.dist_eq] using (le_of_lt (lt_of_not_ge hx)))
        simp [f,hz]
    by_cases hx : x∈Icc (-δ/2) (δ/2)
    · change (Icc (-δ/2) (δ/2)).indicator _ x≤f x
      rw [indicator_of_mem hx]
      have hxa : |x|≤δ/2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
      have hon : b x=1 := b.one_of_mem_closedBall (by simpa [b,gallagherBump,Real.dist_eq] using hxa)
      unfold f
      rw [hon,mul_one]
      exact hCos (hxa.trans (by linarith))
    · change (Icc (-δ/2) (δ/2)).indicator _ x≤f x
      rwa [indicator_of_notMem hx]
  have hI : (∫ x : ℝ,G x)=δ/2 := by
    unfold G
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hI, ← hRe] at hGoal
  exact hGoal.trans (Complex.re_le_norm _)

end
end Patience.Sharp
end
