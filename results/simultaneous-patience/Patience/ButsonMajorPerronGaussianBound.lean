module
public import Patience.ButsonMajorPerronGaussianNear
public import Patience.ButsonMajorPerronCosine

/-! # The source Lemma 9 Gaussian estimate, isolating its central long frequencies -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
noncomputable section

private theorem line_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem perron_norm_trivial {a : ℝ} (ha : 0<a) (y t : ℝ) :
    ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ friableRealZeta y a := by
  have hm : 0≤smoothPerronPrimeCosineMass y a t := by
    unfold smoothPerronPrimeCosineMass
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity))
  have he : exp (-smoothPerronPrimeCosineMass y a t/4) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact (smoothPerronEuler_cosine_damping ha y t).trans
    (mul_le_of_le_one_right (friableRealZeta_pos y ha).le he)

/-- Exact Gaussian integrability and triangle-inequality reduction; no
bound on the middle arc is required for this statement. -/
theorem smoothPerronGaussianMass_le_norm_integral {x a Z : ℝ}
    (hx : 0<x) (ha : 0<a) (hZ : 0<Z) (y : ℝ) :
    (√(2*π)*Z*exp (-a^2/(2*Z^2)))*smoothPerronGaussianMass x y Z ≤
      x^a*(∫ t : ℝ, exp (-t^2/(2*Z^2))*‖smoothPerronEuler y (smoothPerronLine a t)‖) := by
  let G (t : ℝ) := Complex.exp ((-1/(2*(Z:ℂ)^2))*(t:ℂ)^2 +
    Complex.I*((a/Z^2:ℝ):ℂ)*(t:ℂ)+smoothPerronLine a t*(log x:ℂ))
  let D := √(2*π)*Z*exp (-a^2/(2*Z^2))
  let H (t : ℝ) := exp (-t^2/(2*Z^2))
  let f (t : ℝ) := ‖smoothPerronEuler y (smoothPerronLine a t)‖
  have h := smoothPerronGaussianMass_transform hx ha hZ y
  change (∫ t, G t*smoothPerronEuler y (smoothPerronLine a t)) =
    (D:ℂ)*(smoothPerronGaussianMass x y Z:ℂ) at h
  have hnorm (t : ℝ) : ‖G t‖ = H t*x^a := by
    unfold G H
    have hc : (-1/(2*(Z:ℂ)^2)) = ((-1/(2*Z^2):ℝ):ℂ) := by push_cast; ring
    rw [hc,Complex.norm_exp,rpow_def_of_pos hx,← exp_add]
    congr 1
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,sub_zero,add_zero,
      line_re,← Complex.ofReal_pow]
    ring
  have hM : 0≤smoothPerronGaussianMass x y Z := tsum_nonneg (fun _ => (exp_pos _).le)
  change D*smoothPerronGaussianMass x y Z ≤ x^a*(∫ t, H t*f t)
  calc
    _ = ‖∫ t, G t*smoothPerronEuler y (smoothPerronLine a t)‖ := by
      rw [h,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by unfold D; positivity),abs_of_nonneg hM]
    _ ≤ ∫ t, ‖G t*smoothPerronEuler y (smoothPerronLine a t)‖ := norm_integral_le_integral_norm _
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change ‖G t*smoothPerronEuler y (smoothPerronLine a t)‖ = x^a*(H t*f t)
        rw [norm_mul,hnorm]
        unfold f
        ring

/-- The three-frequency Gaussian integral in Lemma 9. Only the actual
middle-band Euler-product damping is left as a premise. -/
theorem smoothPerronGaussian_norm_three_ranges {a Z η : ℝ}
    (ha : 0<a) (hZ : 1≤Z) (hη : 0≤η) (y : ℝ)
    (hm : ∀ t : ℝ, 1≤|t| → |t|≤Z^2 →
      ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ η*friableRealZeta y a) :
    (∫ t : ℝ, exp (-t^2/(2*Z^2))*‖smoothPerronEuler y (smoothPerronLine a t)‖) ≤
      friableRealZeta y a * (2+η*(√(2*π)*Z)+2*√π) := by
  let H (t : ℝ) := exp (-t^2/(2*Z^2))
  let H₂ (t : ℝ) := exp (-t^2/(4*Z^2))
  let E := exp (-Z^2/4)
  let J (t : ℝ) := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) t
  let S := friableRealZeta y a
  let F (t : ℝ) := H t*‖smoothPerronEuler y (smoothPerronLine a t)‖
  have hZ₀ : 0<Z := zero_lt_one.trans_le hZ
  have hS : 0<S := friableRealZeta_pos y ha
  have hH : Integrable H := by
    have E : H = fun t : ℝ => exp (-(2*Z^2)⁻¹*t^2) := by
      funext t; unfold H; congr 1; ring
    rw [E]
    exact integrable_exp_neg_mul_sq (by positivity)
  have hH₂ : Integrable H₂ := by
    have E : H₂ = fun t : ℝ => exp (-(4*Z^2)⁻¹*t^2) := by
      funext t; unfold H₂; congr 1; ring
    rw [E]
    exact integrable_exp_neg_mul_sq (by positivity)
  have hJ : Integrable J := by
    unfold J
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne
  have hcont : Continuous F := by
    have hz : Continuous (smoothPerronLine a) := by unfold smoothPerronLine; fun_prop
    have hEuler : Continuous (fun t => smoothPerronEuler y (smoothPerronLine a t)) := by
      unfold smoothPerronEuler
      apply continuous_finsetProd
      intro p hp
      have H : Continuous (fun t => 1-smoothPerronGeo p (smoothPerronLine a t)) := by
        unfold smoothPerronGeo
        fun_prop
      exact H.inv₀ (fun t h => by
        have hh := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1
          (z:=smoothPerronLine a t) (by simpa only [line_re] using ha)
        rw [← sub_eq_zero.mp h,norm_one] at hh
        exact (lt_irrefl _) hh)
    unfold F H
    exact (by fun_prop : Continuous (fun t : ℝ => exp (-t^2/(2*Z^2)))).mul hEuler.norm
  have hInt : Integrable F := (hH.mul_const S).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F H; positivity)]
      exact mul_le_mul_of_nonneg_left (perron_norm_trivial ha y t) (by unfold H; positivity))
  have hpoint (t : ℝ) : F t≤S*(J t+η*H t+E*H₂ t) := by
    have hH₀ : 0≤H t := (exp_pos _).le
    have hE₀ : 0≤E*H₂ t := by unfold H₂ E; positivity
    have hηH : 0≤η*H t := mul_nonneg hη hH₀
    by_cases h₁ : t∈Icc (-1:ℝ) 1
    · have hH₁ : H t≤1 := exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      unfold F J
      rw [indicator_of_mem h₁]
      exact ((mul_le_mul hH₁ (perron_norm_trivial ha y t) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul S)).trans (by nlinarith [mul_nonneg hS.le hηH,mul_nonneg hS.le hE₀])
    · have h₁' : 1≤|t| := by
        by_contra! hlt
        exact h₁ (by rw [mem_Icc,← abs_le]; exact hlt.le)
      unfold J
      rw [indicator_of_notMem h₁,zero_add]
      by_cases h₂ : |t|≤Z^2
      · unfold F
        calc
          _ ≤ H t*(η*S) := mul_le_mul_of_nonneg_left (hm t h₁' h₂) hH₀
          _ = S*(η*H t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE₀) hS.le
      · have hh : Z^2≤|t| := (lt_of_not_ge h₂).le
        have hH₃ : H t≤E*H₂ t := by
          unfold H H₂ E
          rw [← exp_add,exp_le_exp]
          have htsq : Z^4≤t^2 := by
            rw [← sq_abs,show Z^4=(Z^2)^2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg _) hh _
          have h := div_le_div_of_nonneg_right htsq (by positivity : 0≤4*Z^2)
          have hcan : Z^4/(4*Z^2)=Z^2/4 := by field_simp
          rw [hcan] at h
          simp only [neg_div]
          linarith only [h,show t^2/(2*Z^2)=(t^2/(4*Z^2))*2 by ring]
        unfold F
        calc
          _ ≤ (E*H₂ t)*S := mul_le_mul hH₃ (perron_norm_trivial ha y t) (norm_nonneg _) hE₀
          _ ≤ _ := by nlinarith [mul_nonneg hS.le hηH]
  have hBInt : Integrable (fun t => S*(J t+η*H t+E*H₂ t)) :=
    ((hJ.add (hH.const_mul η)).add (hH₂.const_mul E)).const_mul S
  have hIH : (∫ t, H t)=√(2*π)*Z := by
    unfold H
    have he : (fun t : ℝ => exp (-t^2/(2*Z^2))) = fun t : ℝ => exp (-(2*Z^2)⁻¹*t^2) := by
      funext t
      congr 1
      ring
    rw [he,integral_gaussian,div_inv_eq_mul,show π*(2*Z^2)=2*π*Z^2 by ring,
      sqrt_mul (by positivity : 0≤2*π),sqrt_sq hZ₀.le]
  have hIH₂ : (∫ t, H₂ t)=2*√π*Z := by
    unfold H₂
    have he : (fun t : ℝ => exp (-t^2/(4*Z^2))) = fun t : ℝ => exp (-(4*Z^2)⁻¹*t^2) := by
      funext t
      congr 1
      ring
    rw [he,integral_gaussian,div_inv_eq_mul,show π*(4*Z^2)=4*(π*Z^2) by ring,
      sqrt_mul (by norm_num : (0:ℝ)≤4),sqrt_mul pi_pos.le,sqrt_sq hZ₀.le]
    rw [show √(4:ℝ)=2 by
      simpa only [show (2:ℝ)^2=4 by norm_num] using (sqrt_sq (by norm_num : (0:ℝ)≤2))]
    ring
  have hIJ : (∫ t, J t)=2 := by
    unfold J
    rw [integral_indicator measurableSet_Icc,integral_const,smul_eq_mul,mul_one]
    change ((volume.restrict (Icc (-1:ℝ) 1)) univ).toReal = _
    rw [Measure.restrict_apply_univ]
    exact (Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ)≤1)).trans (by norm_num)
  have hEZ : E*Z≤1 := by
    unfold E
    rw [neg_div,exp_neg,← div_eq_inv_mul]
    apply (div_le_one (exp_pos _)).mpr
    have h := add_one_le_exp (Z^2/4)
    nlinarith [sq_nonneg (Z-2)]
  change (∫ t, F t)≤S*_
  refine (integral_mono hInt hBInt hpoint).trans ?_
  rw [integral_const_mul]
  change S*(∫ t, (J+(fun r => η*H r)) t + E*H₂ t) ≤ _
  rw [integral_add (hJ.add (hH.const_mul η)) (hH₂.const_mul E)]
  change S*((∫ t, J t+η*H t)+(∫ t, E*H₂ t)) ≤ _
  rw [integral_add hJ (hH.const_mul η),integral_const_mul,integral_const_mul,hIJ,hIH,hIH₂]
  apply mul_le_mul_of_nonneg_left _ hS.le
  have Htail := mul_le_mul_of_nonneg_left hEZ (by positivity : 0≤2*√π)
  nlinarith

end
end Patience.Sharp
