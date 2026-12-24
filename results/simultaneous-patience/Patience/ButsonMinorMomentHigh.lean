module
public import Patience.ButsonAnalyticArcs
import Mathlib.MeasureTheory.Integral.Layercake

/-! The distribution-to-moment part of Drappeau–Shao §6.1 for the
degree-one 29/10 moment. This does not assume or prove Proposition 6.2. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Real
open scoped Interval
noncomputable section

/-- The source level set for the actual unweighted sum, on the phase period. -/
def smoothMomentHigh (N : ℕ) (y γ : ℝ) : Set ℝ :=
  Ico 0 1 ∩ {θ | γ * (friables N y).card ≤ ‖smoothCircleWave N y θ‖}

theorem measurableSet_smoothMomentHigh (N : ℕ) (y γ : ℝ) :
    MeasurableSet (smoothMomentHigh N y γ) :=
  measurableSet_Ico.inter (measurableSet_le measurable_const
    (continuous_smoothCircleWave N y).norm.measurable)

theorem smoothCircleWave_norm_le_card (N : ℕ) (y θ : ℝ) :
    ‖smoothCircleWave N y θ‖ ≤ (friables N y).card := by
  unfold smoothCircleWave
  refine (norm_sum_le _ _).trans_eq ?_
  have hn (t : ℝ) : ‖smoothCircleChar t‖=1 := by
    simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  simp only [hn, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The high-value moment follows by layer cake from the actual level-set
measure inequality in §6.1. Its exponent is s+k=49/20 with 2s=29/10. -/
theorem smoothMomentHigh_integral_of_distribution {N : ℕ} (hN : 0<N)
    (y γ C : ℝ) (_hγ : 0<γ) (hγ1 : γ≤1) (hC : 0≤C)
    (htail : ∀ v ∈ Icc γ 1, (volume : Measure ℝ).real (smoothMomentHigh N y v) ≤
      C * v^(-(49:ℝ)/20) / N) :
    (∫ θ in smoothMomentHigh N y γ, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
      ((58:ℝ)/9) * C * ((friables N y).card : ℝ)^((29:ℝ)/10) / N := by
  let P : ℝ := (friables N y).card
  let f : ℝ → ℝ := fun θ => ‖smoothCircleWave N y θ‖ / P
  let S := smoothMomentHigh N y γ
  let μ := (volume : Measure ℝ).restrict S
  have hP : 0<P := by
    change (0:ℝ)<(friables N y).card
    exact_mod_cast friable_count_pos hN y
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hf (θ : ℝ) : 0≤f θ := div_nonneg (norm_nonneg _) hP.le
  have hf1 (θ : ℝ) : f θ≤1 :=
    (div_le_one hP).mpr (smoothCircleWave_norm_le_card N y θ)
  have hS : S ⊆ Ico (0:ℝ) 1 := inter_subset_left
  have hc : Continuous (fun θ => f θ^((29:ℝ)/10)) :=
    ((continuous_smoothCircleWave N y).norm.div_const P).rpow_const (fun _ => Or.inr (by norm_num))
  have hi : Integrable (fun θ => f θ^((29:ℝ)/10)) μ :=
    hc.continuousOn.integrableOn_Icc.mono_set (hS.trans Ico_subset_Icc_self)
  let g : ℝ → ℝ := fun t => μ.real {θ | t≤f θ^((29:ℝ)/10)}
  have hg (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : g t ≤ (C/(N:ℝ))*t^(-(49:ℝ)/58) := by
    let v := max γ (t^((10:ℝ)/29))
    have hv : v∈Icc γ 1 :=
      ⟨le_max_left ..,max_le hγ1 (Real.rpow_le_one ht.1.le ht.2 (by norm_num))⟩
    have hsubset : {θ | t≤f θ^((29:ℝ)/10)} ∩ S ⊆ smoothMomentHigh N y v := by
      intro θ hθ
      refine ⟨hθ.2.1, (le_div_iff₀ hP).1 (max_le ((le_div_iff₀ hP).2 hθ.2.2) ?_)⟩
      have hm := Real.rpow_le_rpow ht.1.le hθ.1 (by norm_num : (0:ℝ)≤10/29)
      rwa [← Real.rpow_mul (hf θ), show (29:ℝ)/10*(10/29)=1 by norm_num,Real.rpow_one] at hm
    have hfinite : (volume : Measure ℝ) (smoothMomentHigh N y v) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (inter_subset_left : smoothMomentHigh N y v ⊆ Ico 0 1))
        (measure_Ico_lt_top (μ:=volume))).ne
    calc
      g t = (volume : Measure ℝ).real ({θ | t≤f θ^((29:ℝ)/10)} ∩ S) :=
        measureReal_restrict_apply (measurableSet_le measurable_const hc.measurable)
      _ ≤ (volume : Measure ℝ).real (smoothMomentHigh N y v) :=
        measureReal_mono hsubset hfinite
      _ ≤ C*v^(-(49:ℝ)/20)/N := htail v hv
      _ ≤ (C/(N:ℝ))*t^(-(49:ℝ)/58) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hN'.le
        apply mul_le_mul_of_nonneg_left _ hC
        have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht.1 ((10:ℝ)/29))
          (le_max_right γ (t^((10:ℝ)/29))) (by norm_num : -(49:ℝ)/20≤0)
        rwa [← Real.rpow_mul ht.1.le, show (10:ℝ)/29*(-49/20)= -49/58 by norm_num] at hh
  have hμ : μ univ ≠ ⊤ := by
    change (volume : Measure ℝ).restrict S univ ≠ ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ((measure_mono hS).trans_lt (measure_Ico_lt_top (μ:=volume))).ne
  have hgint : IntegrableOn g (Ioc (0:ℝ) 1) := by
    have ha : Antitone g :=
      fun u v huv => measureReal_mono (fun t ht => huv.trans ht)
        ((measure_mono (subset_univ _)).trans_lt hμ.lt_top).ne
    exact (ha.intervalIntegrable : IntervalIntegrable g volume 0 1).1
  have hri : IntervalIntegrable (fun t : ℝ => t^(-(49:ℝ)/58)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint : (∫ θ in S, f θ^((29:ℝ)/10)) ≤ (C/(N:ℝ))*((58:ℝ)/9) := by
    rw [hi.integral_eq_integral_Ioc_meas_le
      (Filter.Eventually.of_forall fun θ => Real.rpow_nonneg (hf θ) _)
      (Filter.Eventually.of_forall fun θ => Real.rpow_le_one (hf θ) (hf1 θ) (by norm_num))]
    change (∫ t in Ioc (0:ℝ) 1, g t) ≤ _
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) 1, (C/(N:ℝ))*t^(-(49:ℝ)/58) :=
        setIntegral_mono_on hgint ((hri.1).const_mul _) measurableSet_Ioc hg
      _ = _ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num))]
        norm_num
  have he (θ : ℝ) : ‖smoothCircleWave N y θ‖^((29:ℝ)/10) =
      P^((29:ℝ)/10)*f θ^((29:ℝ)/10) := by
    rw [← Real.mul_rpow hP.le (hf θ)]
    congr 1
    exact (mul_div_cancel₀ _ hP.ne').symm
  simp_rw [he, integral_const_mul]
  calc
    _ ≤ P^((29:ℝ)/10)*((C/(N:ℝ))*((58:ℝ)/9)) :=
       mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hP.le _)
    _ = _ := by ring

end
end Patience.Sharp
