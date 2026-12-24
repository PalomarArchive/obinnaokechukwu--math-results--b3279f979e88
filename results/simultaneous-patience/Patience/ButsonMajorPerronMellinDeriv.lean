module
public import Patience.ButsonMajorPerronMellinWave
public import Mathlib.Analysis.MellinTransform

/-! # The actual signed Mellin coefficient and its first two derivatives

The degree-one instances of the logarithmic-weight integrals used
in Drappeau–Shao Lemma 4.1 and the final weighted Taylor step of
Proposition 4.5. Derivatives are proved for the genuine integral.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set MeasureTheory Asymptotics
open scoped Topology Interval
noncomputable section

/-- The j-th literal logarithmic moment of the degree-one Mellin
integrand on the compact source support. -/
def smoothMellinMoment (ell : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1,
    weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t))

private def mellinMomentInput (ell : ℝ) (j : ℕ) : ℝ → ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun t => (log t:ℂ)^j*smoothCircleChar (ell*t))

private theorem norm_mellinOscillation (ell t : ℝ) :
    ‖smoothCircleChar (ell*t)‖=1 := by
  simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]

private theorem norm_mellinMomentInput_le (ell : ℝ) (j : ℕ) (t : ℝ) :
    ‖mellinMomentInput ell j t‖ ≤ |log t|^j := by
  by_cases ht : t∈Ioc (0:ℝ) 1
  · rw [mellinMomentInput,indicator_of_mem ht,norm_mul,norm_mellinOscillation,mul_one,
      norm_pow,Complex.norm_real,Real.norm_eq_abs]
  · rw [mellinMomentInput,indicator_of_notMem ht,norm_zero]
    positivity

private theorem mellinMoment_locallyIntegrable (ell : ℝ) (j : ℕ) :
    LocallyIntegrableOn (mellinMomentInput ell j) (Ioi 0) := by
  have H : ContinuousOn (fun t : ℝ => (|log t|^j:ℝ)) (Ioi 0) :=
    (continuous_id.continuousOn.log (fun _ h => (mem_Ioi.mp h).ne')).abs.pow _
  apply (H.locallyIntegrableOn measurableSet_Ioi).mono
  · unfold mellinMomentInput smoothCircleChar
    exact ((by fun_prop : Measurable
      (fun t : ℝ => (log t:ℂ)^j*Complex.exp (2*(π:ℂ)*Complex.I*(ell*t:ℝ)))).indicator
        measurableSet_Ioc).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact norm_mellinMomentInput_le ell j t)

private theorem mellinMoment_top (a ell : ℝ) (j : ℕ) :
    mellinMomentInput ell j =O[atTop] fun t => t^(-a) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hn : t∉Ioc (0:ℝ) 1 := fun h => not_le_of_gt ht h.2
  rw [mellinMomentInput,indicator_of_notMem hn,norm_zero,one_mul]
  exact norm_nonneg _

private theorem mellinMoment_bot {b : ℝ} (hb : 0<b) (ell : ℝ) (j : ℕ) :
    mellinMomentInput ell j =O[𝓝[>] 0] fun t => t^(-b) := by
  have H := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j:ℝ) (neg_neg_of_pos hb)).isBigO
  obtain ⟨K,hK⟩ := H.isBigOWith
  apply IsBigO.of_bound K
  filter_upwards [hK.bound] with t ht
  refine (norm_mellinMomentInput_le ell j t).trans ?_
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (show 0≤|log t|^j from pow_nonneg (abs_nonneg _) _)] at ht
  exact ht

private theorem mellinMoment_eq_mellin (ell : ℝ) (j : ℕ) (z : ℂ) :
    smoothMellinMoment ell j z=mellin (mellinMomentInput ell j) z := by
  unfold smoothMellinMoment mellin mellinMomentInput
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [← indicator_smul,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,smul_eq_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  unfold weightedPower
  dsimp only
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    Complex.ofReal_log ht.1.le,mul_comm (Complex.log (t:ℂ))]

private theorem mellinMoment_next_input (ell : ℝ) (j : ℕ) :
    (fun t => log t • mellinMomentInput ell j t) = mellinMomentInput ell (j+1) := by
  funext t
  by_cases ht : t∈Ioc (0:ℝ) 1
  · simp only [mellinMomentInput,indicator_of_mem ht,Complex.real_smul,pow_succ]
    ring
  · simp only [mellinMomentInput,indicator_of_notMem ht,smul_zero]

/-- Complex differentiation gives exactly the next logarithmic
moment on the true positive half-plane. -/
theorem hasDerivAt_smoothMellinMoment {z : ℂ} (hz : 0<z.re) (ell : ℝ) (j : ℕ) :
    HasDerivAt (smoothMellinMoment ell j) (smoothMellinMoment ell (j+1) z) z := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow
    (mellinMoment_locallyIntegrable ell j) (mellinMoment_top (z.re+1) ell j)
    (by linarith) (mellinMoment_bot (by positivity : 0<z.re/2) ell j) (by linarith)).2
  rw [mellinMoment_next_input,← mellinMoment_eq_mellin] at h
  rw [show mellin (mellinMomentInput ell j)=smoothMellinMoment ell j from
    funext fun s => (mellinMoment_eq_mellin ell j s).symm] at h
  exact h

theorem smoothMellinWave_eq_moment_zero (ell : ℝ) (z : ℂ) :
    smoothMellinWave ell z=z*smoothMellinMoment ell 0 z := by
  simp only [smoothMellinWave,smoothMellinMoment,pow_zero,one_mul]

theorem hasDerivAt_smoothMellinWave {z : ℂ} (hz : 0<z.re) (ell : ℝ) :
    HasDerivAt (smoothMellinWave ell)
      (smoothMellinMoment ell 0 z+z*smoothMellinMoment ell 1 z) z := by
  rw [show smoothMellinWave ell=(fun s => s*smoothMellinMoment ell 0 s) from funext (smoothMellinWave_eq_moment_zero ell)]
  convert (hasDerivAt_id z).mul (hasDerivAt_smoothMellinMoment hz ell 0) using 1
  · rfl
  · simp only [id_eq,one_mul,zero_add]

theorem hasDerivAt_smoothMellinWaveSlope {z : ℂ} (hz : 0<z.re) (ell : ℝ) :
    HasDerivAt (fun s => smoothMellinMoment ell 0 s+s*smoothMellinMoment ell 1 s)
      (2*smoothMellinMoment ell 1 z+z*smoothMellinMoment ell 2 z) z := by
  convert (hasDerivAt_smoothMellinMoment hz ell 0).add
    ((hasDerivAt_id z).mul (hasDerivAt_smoothMellinMoment hz ell 1)) using 1
  · rfl
  · simp only [id_eq,one_mul]
    ring

end
end Patience.Sharp
