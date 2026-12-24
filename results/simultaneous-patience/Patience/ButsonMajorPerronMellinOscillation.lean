module
public import Patience.ButsonMajorPerronMellinAmplitude
public import Patience.ButsonMajorPerronMellinTailBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Degree-one complex oscillatory Mellin estimates with log weights

Drappeau–Shao, Lemma 4.1, restricted to a compact real-part range
and bounded imaginary part. The near and far portions are estimated
on the literal cutoff integral, even for logarithmic moments j=1,2.
-/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

private theorem mellin_angular (ell t : ℝ) :
    smoothCircleChar (ell*t)=smoothArchAngular (2*π*ell) t := by
  unfold smoothCircleChar smoothArchAngular
  congr 1
  push_cast
  ring

private theorem mellinLog_integrable {ε : ℝ} (hε : 0<ε) {z : ℂ} (hz : ε<z.re)
    (ell : ℝ) (j : ℕ) (r : ℝ) (hr : 0≤r) (hr₁ : r≤1) :
    IntervalIntegrable (fun t => smoothMellinAmplitude j z t*smoothCircleChar (ell*t))
      volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  have h := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=r)
    (by linarith : -1<z.re-ε-1)).const_mul ((j.factorial:ℝ)/ε^j)
  have hg := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp h
  apply hg.mono' (by unfold smoothMellinAmplitude smoothCircleChar weightedPower; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul,show ‖smoothCircleChar (ell*t)‖=1 by
      simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re],mul_one]
  exact norm_smoothMellinAmplitude_le hε ht.1 (ht.2.trans hr₁) j z

/-- Actual power-frequency decay for every genuine logarithmic moment,
uniform in the indicated strip. The ε loss is the standard absorption
of fixed log powers. -/
theorem smoothMellinMoment_oscillatory {b ε B : ℝ} (hε : 0<ε) (hb : ε<b) (hB : 0≤B)
    (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (ell : ℝ) (z : ℂ), b≤z.re → z.re≤1 → ‖z-1‖≤B →
      ‖smoothMellinMoment ell j z‖≤C*(1+|ell|)^(ε-z.re) := by
  let P := (j.factorial:ℝ)/ε^j
  let D := B*P+j*(((j-1).factorial:ℝ)/ε^(j-1))
  let C := 2*(P/(b-ε)) + (P/(b-ε)+4*(2*P+D/ε))
  have hP : 0<P := by unfold P; positivity
  have hD : 0≤D := by unfold D; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ell z hz₁ hz₂ hzB
  let σ := z.re-ε
  let u := 2*π*ell
  let g (t : ℝ) := smoothMellinAmplitude j z t*smoothCircleChar (ell*t)
  have hσ : 0<σ := sub_pos.mpr (hb.trans_le hz₁)
  have hσ₁ : σ<1 := by unfold σ; linarith
  have hσ₀ : ε≤1-σ := by unfold σ; linarith
  have hBσ : 0<b-ε := sub_pos.mpr hb
  have hQ : 0<1+|ell| := by positivity
  have hU : |ell|≤|u| := by
    have hπ : 1≤2*π := by linarith [Real.pi_gt_three]
    unfold u
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*π)]
    exact le_mul_of_one_le_left (abs_nonneg _) hπ
  have hNear (r : ℝ) (hr : 0≤r) (hr₁ : r≤1) :
      ‖∫ t in (0:ℝ)..r, g t‖≤(P/(b-ε))*r^σ := by
    have H := smoothMellinMoment_near_bound hε hr hr₁ (hb.trans_le hz₁) ell j
    have hE : (∫ t in (0:ℝ)..r, g t)=
        ∫ t in (0:ℝ)..r, weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      unfold g smoothMellinAmplitude
      ring
    rw [hE]
    refine H.trans ?_
    calc
      _ = P*(σ⁻¹*r^σ) := by unfold P σ; ring
      _ ≤ P*((b-ε)⁻¹*r^σ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hBσ (by unfold σ; linarith))
          (rpow_nonneg hr _)) hP.le
      _ = _ := by ring
  change ‖∫ t in (0:ℝ)..1, weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t))‖≤_
  have hEq : (∫ t in (0:ℝ)..1, weightedPower t (z-1)*((log t:ℂ)^j*smoothCircleChar (ell*t))) =
      ∫ t in (0:ℝ)..1,g t := by
    apply intervalIntegral.integral_congr
    intro t _
    unfold g smoothMellinAmplitude
    ring
  rw [hEq]
  by_cases hSmall : |u|≤1
  · have hQ₂ : 1+|ell|≤2 := by linarith only [hU,hSmall]
    have hPow : (1+|ell|)^σ≤2 := by
      calc
        _ ≤ (1+|ell|)^(1:ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ell]) hσ₁.le
        _ ≤ _ := by rwa [rpow_one]
    have hPow' : 1≤2*(1+|ell|)^(ε-z.re) := by
      rw [show ε-z.re= -σ by unfold σ; ring,rpow_neg hQ.le,← div_eq_mul_inv]
      exact (le_div_iff₀ (rpow_pos_of_pos hQ _)).mpr (by simpa only [one_mul] using hPow)
    calc
      _ ≤ P/(b-ε) := by simpa only [one_rpow,mul_one] using hNear 1 zero_le_one le_rfl
      _ ≤ (P/(b-ε))*(2*(1+|ell|)^(ε-z.re)) :=
        le_mul_of_one_le_right (by positivity) hPow'
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hQ.le _)
        unfold C
        have h : 0≤P/(b-ε)+4*(2*P+D/ε) := by positivity
        linarith
  · let h := (1+|u|)⁻¹
    have hu₁ : 1 < |u| := lt_of_not_ge hSmall
    have hu₀ : 0 < |u| := zero_lt_one.trans hu₁
    have hu : u≠0 := abs_pos.mp hu₀
    have hh : 0<h := by unfold h; positivity
    have hh₁ : h≤1 := by
      unfold h
      exact (inv_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg u])
    have h_cont : ContinuousOn (smoothMellinAmplitude j z) (Icc h 1) := by
      intro t ht
      exact (hasDerivAt_smoothMellinAmplitude (hh.trans_le ht.1) j z).continuousAt.continuousWithinAt
    have hd_cont : ContinuousOn (smoothMellinAmplitudeDeriv j z) (Icc h 1) := by
      have hLog : ContinuousOn (fun t : ℝ => log t) (Icc h 1) :=
        continuous_id.continuousOn.log (fun _ ht => (hh.trans_le ht.1).ne')
      have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc h 1) :=
        continuous_id.continuousOn.inv₀ (fun _ ht => (hh.trans_le ht.1).ne')
      have hL : ContinuousOn (fun t : ℝ => (log t:ℂ)) (Icc h 1) :=
        Complex.continuous_ofReal.comp_continuousOn hLog
      have hp (s : ℂ) : ContinuousOn (fun t : ℝ => weightedPower t s) (Icc h 1) :=
        (hL.const_mul s).cexp
      exact (((hp (z-2)).const_mul (z-1)).mul (hL.pow j)).add
        ((hp (z-1)).mul (((hL.pow (j-1)).const_mul (j:ℂ)).mul
          (Complex.continuous_ofReal.comp_continuousOn hInv)))
    have hf (t : ℝ) (ht : t∈Icc h 1) : ‖smoothMellinAmplitude j z t‖≤P*t^(σ-1) :=
      norm_smoothMellinAmplitude_le hε (hh.trans_le ht.1) ht.2 j z
    have hf' (t : ℝ) (ht : t∈Icc h 1) : ‖smoothMellinAmplitudeDeriv j z t‖≤D*t^(σ-2) :=
      norm_smoothMellinAmplitudeDeriv_le hε (hh.trans_le ht.1) ht.2 j hzB
    have hTail := smoothMellin_weighted_tail hh hh₁ hσ₁ hu hP.le hD h_cont hd_cont
      (fun t ht => hasDerivAt_smoothMellinAmplitude (hh.trans_le ht.1) j z) hf hf'
    have hI₁ := mellinLog_integrable hε (hb.trans_le hz₁) ell j h hh.le hh₁
    have hI₂ : IntervalIntegrable g volume h 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hh₁]
      exact h_cont.mul (by unfold smoothCircleChar; fun_prop : Continuous
        (fun t : ℝ => smoothCircleChar (ell*t))).continuousOn
    have hFar : ‖∫ t in h..1,g t‖≤4*(2*P+D/ε)*h^σ := by
      have hO : (∫ t in h..1,g t)=∫ t in h..1,smoothMellinAmplitude j z t*smoothArchAngular u t := by
        apply intervalIntegral.integral_congr
        intro t _
        unfold g u
        rw [mellin_angular]
      rw [hO]
      refine hTail.trans ?_
      have hInv : (2/|u|)*h⁻¹≤4 := by
        unfold h
        rw [inv_inv,div_mul_eq_mul_div,div_le_iff₀ hu₀]
        linarith
      have he : h^(σ-1)=h^σ*h⁻¹ := by rw [rpow_sub hh,rpow_one,div_eq_mul_inv]
      rw [he]
      calc
        _ = ((2/|u|)*h⁻¹)*(2*P+D/(1-σ))*h^σ := by ring
        _ ≤ 4*(2*P+D/ε)*h^σ := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hh.le _)
          apply mul_le_mul hInv _ (by positivity) (by norm_num)
          exact add_le_add_right (div_le_div_of_nonneg_left hD hε hσ₀) _
    have hPower : h^σ≤(1+|ell|)^(ε-z.re) := by
      unfold h
      rw [inv_rpow (by positivity : 0≤1+|u|),← rpow_neg (by positivity : 0≤1+|u|),
        show ε-z.re= -σ by unfold σ; ring]
      exact rpow_le_rpow_of_nonpos hQ (by linarith only [hU]) (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
    refine (norm_add_le _ _).trans ((add_le_add (hNear h hh.le hh₁) hFar).trans ?_)
    calc
      _ = (P/(b-ε)+4*(2*P+D/ε))*h^σ := by ring
      _ ≤ C*(1+|ell|)^(ε-z.re) := mul_le_mul
        (by unfold C; linarith [show 0≤P/(b-ε) by positivity]) hPower
        (rpow_nonneg hh.le _) hC.le

end
end Patience.Sharp
