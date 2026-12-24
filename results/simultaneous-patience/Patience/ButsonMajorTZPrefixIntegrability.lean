module
public import Patience.ButsonMajorTZIntegratedPrimeMean

/-! # Integrability of the true squared prefix for the source detector

A fixed finite upper prime cutoff makes the moving prefix Borel
and bounded on the height/cutoff rectangle. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory

/-- The exact inner squared mean is interval integrable in the
height variable, as required by the zero-window spacing argument. -/
theorem smoothGallagher_prime_inner_intervalIntegrable (χ : ℕ→ℂ) {a b T : ℝ}
    (hab : a≤b) (hT : 0≤T) :
    IntervalIntegrable (fun t => ∫ x in a..b,
      ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2) volume (-T) T := by
  let S := smoothGallagherPrimeWindow (Real.exp a) (Real.exp b)
  let c (p : ℕ) : ℂ := ((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p
  let g (tx : ℝ×ℝ) : ℂ :=
    ∑ p∈S, if (p:ℝ)≤Real.exp tx.2 then
      c p*Complex.exp (((-(Real.log (p:ℝ)*tx.1):ℝ):ℂ)*Complex.I) else 0
  let C := ∑ p∈S, ‖c p‖
  let μ := (volume:Measure ℝ).restrict (Icc (-T) T)
  let ν := (volume:Measure ℝ).restrict (Icc a b)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  have hM : Measurable g := by
    unfold g
    apply Finset.measurable_fun_sum
    intro p hp
    apply Measurable.ite
      (measurableSet_le measurable_const (Real.continuous_exp.measurable.comp measurable_snd))
    · fun_prop
    · exact measurable_const
  have hI : Integrable (fun tx : ℝ×ℝ => ‖g tx‖^2) (μ.prod ν) := by
    refine (integrable_const (C^2)).mono' (hM.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun tx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold g C
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    split_ifs with h
    · rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,mul_one,sub_zero,Real.exp_zero]
      exact le_rfl
    · exact norm_zero.trans_le (norm_nonneg _)
  have hAfter := hI.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T≤T)]
  change Integrable _ μ
  apply hAfter.congr
  apply ae_of_all
  intro t
  change (∫ x : ℝ, ‖g (t,x)‖^2 ∂ν)=
    ∫ x in a..b, ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  change (∫ x in Icc a b, ‖g (t,x)‖^2)=_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hS : S.filter (fun (p : ℕ) => (p:ℝ)≤Real.exp x)=
      smoothGallagherPrimeWindow (Real.exp a) (Real.exp x) := by
    ext p
    simp only [S,smoothGallagherPrimeWindow,mem_filter,mem_saddlePrimes]
    have hz := Real.exp_le_exp.mpr hx.2
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans hz⟩,h.2⟩,h.1.2⟩⟩
  unfold g smoothGallagherPrimeDirichlet smoothGallagherDirichlet c
  rw [← Finset.sum_filter,hS]

end Patience.Sharp
end
