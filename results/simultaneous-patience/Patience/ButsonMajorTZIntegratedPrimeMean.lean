module
public import Patience.ButsonMajorTZPrimeMeanSquare
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The finite prime rectangle in the source §5 integral

The cutoff is a parameter of the actual finite prime polynomial.
On the detector rectangle its square is measurable and bounded.
The Fubini step requires no assumed proof of an inner integral or
its integrability. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory
noncomputable section

private def gallagherPrimeRectPoly (χ : ℕ→ℂ) (a b : ℝ) (xt : ℝ×ℝ) : ℂ :=
    ∑ p∈smoothGallagherPrimeWindow (Real.exp a) (Real.exp b),
      if (p:ℝ)≤Real.exp xt.1 then
        ((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p*
          Complex.exp (((-(Real.log (p:ℝ)*xt.2):ℝ):ℂ)*Complex.I)
      else 0

private theorem gallagherPrimeRectPoly_eq (χ : ℕ→ℂ) {a b x : ℝ} (hx : x≤b) (t : ℝ) :
    gallagherPrimeRectPoly χ a b (x,t)=smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t := by
  unfold gallagherPrimeRectPoly smoothGallagherPrimeDirichlet smoothGallagherDirichlet
  rw [← Finset.sum_filter]
  have hS :
      (smoothGallagherPrimeWindow (Real.exp a) (Real.exp b)).filter (fun (p : ℕ) => (p:ℝ)≤Real.exp x)=
        smoothGallagherPrimeWindow (Real.exp a) (Real.exp x) := by
    ext p
    simp only [smoothGallagherPrimeWindow,mem_filter,mem_saddlePrimes]
    have hb := Real.exp_le_exp.mpr hx
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans hb⟩,h.2⟩,h.1.2⟩⟩
  rw [hS]

private theorem gallagherPrimeRectPoly_measurable (χ : ℕ→ℂ) (a b : ℝ) :
    Measurable (gallagherPrimeRectPoly χ a b) := by
  unfold gallagherPrimeRectPoly
  apply Finset.measurable_fun_sum
  intro p _
  apply Measurable.ite (measurableSet_le measurable_const (Real.continuous_exp.measurable.comp measurable_fst))
  · fun_prop
  · exact measurable_const

private theorem gallagherPrimeRectPoly_norm_le (χ : ℕ→ℂ) (a b : ℝ) (xt : ℝ×ℝ) :
    ‖gallagherPrimeRectPoly χ a b xt‖≤
      ∑ p∈smoothGallagherPrimeWindow (Real.exp a) (Real.exp b),
        ‖((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p‖ := by
  unfold gallagherPrimeRectPoly
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  split_ifs with h
  · rw [norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,mul_one,sub_zero,Real.exp_zero]
    exact le_rfl
  · exact norm_zero.trans_le (norm_nonneg _)

private theorem gallagherPrimeRectPoly_integrable (χ : ℕ→ℂ) (a b T : ℝ) :
    Integrable (fun xt : ℝ×ℝ => ‖gallagherPrimeRectPoly χ a b xt‖^2)
      (((volume:Measure ℝ).restrict (Icc a b)).prod ((volume:Measure ℝ).restrict (Icc (-T) T))) := by
  let μ := (volume:Measure ℝ).restrict (Icc a b)
  let ν := (volume:Measure ℝ).restrict (Icc (-T) T)
  let C := ∑ p∈smoothGallagherPrimeWindow (Real.exp a) (Real.exp b),
    ‖((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p‖
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  change Integrable _ (μ.prod ν)
  refine (integrable_const (C^2)).mono' ?_ ?_
  · exact ((gallagherPrimeRectPoly_measurable χ a b).norm.pow_const 2).aestronglyMeasurable
  · apply ae_of_all
    intro xt
    change ‖‖gallagherPrimeRectPoly χ a b xt‖^2‖≤C^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (gallagherPrimeRectPoly_norm_le χ a b xt) 2

/-- Exact log-cutoff/height Fubini equality for actual finite prime waves. -/
theorem smoothGallagher_prime_integral_swap (χ : ℕ→ℂ) (a b T : ℝ) :
    (∫ t in Icc (-T) T, ∫ x in Icc a b,
      ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2) =
    ∫ x in Icc a b, ∫ t in Icc (-T) T,
      ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2 := by
  let μ := (volume:Measure ℝ).restrict (Icc a b)
  let ν := (volume:Measure ℝ).restrict (Icc (-T) T)
  let f (x t : ℝ) := ‖gallagherPrimeRectPoly χ a b (x,t)‖^2
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := gallagherPrimeRectPoly_integrable χ a b T
  have hEq (x t : ℝ) (hx : x∈Icc a b) :
      f x t=‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2 := by
    unfold f
    rw [gallagherPrimeRectPoly_eq χ hx.2 t]
  calc
    _ = ∫ t, ∫ x, f x t ∂μ ∂ν := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hEq x t hx).symm
    _ = ∫ x, ∫ t, f x t ∂ν ∂μ := (integral_integral_swap hf).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      apply integral_congr_ae
      apply ae_of_all
      intro t
      exact hEq x t hx

/-- Integrated source mean square in logarithmic coordinates. This
is the operation after the pointwise mean square in TZ §5: the
inner prefix is not replaced by an unrelated integrable function. -/
theorem smoothGallagher_prime_integral_of_window {L A B T a b : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B) (hT : 0≤T)
    (ha : Real.log 2≤a) (hab : a≤b) (hOffset : B*max T 3≤Real.exp a) (χ : ℕ→ℂ)
    (hWindow : ∀ x∈Icc a b, ∀ U V : ℝ, 0≤U → U≤V → ∀ c : ℕ→ℂ,
      L*‖∑ p∈((Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime).filter
        (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V), c p*χ p‖^2≤
        A*(V-U+B)*∑ p∈((Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V), ‖c p‖^2) :
    L*(∫ t in Icc (-T) T, ∫ x in Icc a b,
      ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2) ≤
    (b-a)*(((128*Real.pi)*A*Real.log 4)*b*(1+b)) := by
  let H (x : ℝ) := ∫ t in Icc (-T) T, ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2
  let K := ((128*Real.pi)*A*Real.log 4)
  have hK : 0≤K := by
    unfold K
    have hl4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    positivity
  have hi : IntegrableOn H (Icc a b) := by
    have h := (gallagherPrimeRectPoly_integrable χ a b T).integral_prod_left
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change (∫ t in Icc (-T) T, ‖gallagherPrimeRectPoly χ a b (x,t)‖^2)=H x
    unfold H
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change ‖gallagherPrimeRectPoly χ a b (x,t)‖^2=
      ‖smoothGallagherPrimeDirichlet χ (Real.exp a) (Real.exp x) t‖^2
    rw [gallagherPrimeRectPoly_eq χ (mem_Icc.mp hx).2 t]
  have hPoint (x : ℝ) (hx : x∈Icc a b) : L*H x≤K*b*(1+b) := by
    have hx₀ : 0≤x := (Real.log_nonneg (by norm_num : (1:ℝ)≤2)).trans (ha.trans hx.1)
    have hb₀ : 0≤b := hx₀.trans hx.2
    have h := smoothGallagher_prime_mean_square_exp_of_window hL hA hB hT
      (ha.trans hx.1) hOffset χ (hWindow x hx)
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hK) (add_le_add_right hx.2 1)
      (by positivity) (by positivity))
  rw [smoothGallagher_prime_integral_swap]
  change L*(∫ x in Icc a b,H x) ≤ _
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hi.const_mul _) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc hPoint).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hab]

end
end Patience.Sharp
end
