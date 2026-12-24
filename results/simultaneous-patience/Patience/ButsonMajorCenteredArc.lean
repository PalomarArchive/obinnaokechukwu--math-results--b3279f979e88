module
public import Patience.ButsonMajorCubicError
public import Patience.ButsonAnalyticArchTruncation

/-! # The explicit centered per-arc estimate in §8.1

The height kernel integrates with the required q and N scaling.
The only analytic input not already proved in the model is the actual
pointwise approximation of the normalized friable wave. -/

@[expose] public section
namespace Patience.Sharp
open Set Real MeasureTheory
open scoped Interval FourierTransform
noncomputable section

/-- Integrating the actual q(1+N|δ|) kernel loses precisely a factor N⁻¹. -/
theorem smoothMajorHeight_integral_le {N q : ℕ} (hN : 0<N) (hq : 0<q)
    {D t : ℝ} (hD : 0≤D) (ht : 1<t) :
    (∫ δ in Icc (-D) D, (smoothMajorHeight N q δ)^(-t)) ≤
      2*(q:ℝ)^(-t)/(N:ℝ)/(t-1) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  let f (δ : ℝ) := (smoothMajorHeight N q δ)^(-t)
  have hEven : Function.Even f := by
    intro δ
    simp [f,smoothMajorHeight,abs_neg]
  have hb : -D≤D := by linarith
  have hc : Continuous f := by
    have h0 : Continuous (smoothMajorHeight N q) := by unfold smoothMajorHeight; fun_prop
    apply h0.rpow_const
    intro δ
    left
    unfold smoothMajorHeight
    positivity
  change (∫ δ in Icc (-D) D, f δ) ≤ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-D) 0) (hc.intervalIntegrable 0 D)]
  have hneg : (∫ δ in (-D:ℝ)..0, f δ) = ∫ δ in (0:ℝ)..D, f δ := by
    calc
      _ = ∫ δ in (0:ℝ)..D, f (-δ) := by
        simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := D) f).symm
      _ = _ := intervalIntegral.integral_congr (fun δ _ => hEven δ)
  rw [hneg,← two_mul]
  have hpos : (∫ δ in (0:ℝ)..D, f δ) =
      (q:ℝ)^(-t)*(N:ℝ)⁻¹*(∫ v in (1:ℝ)..(1+N*D), v^(-t)) := by
    have hEq (δ : ℝ) (hδ : δ ∈ [[(0:ℝ),D]]) :
        f δ = (q:ℝ)^(-t)*(1+(N:ℝ)*δ)^(-t) := by
      have hd0 : 0≤δ := by
        rw [uIcc_of_le hD] at hδ
        exact hδ.1
      unfold f smoothMajorHeight
      rw [abs_of_nonneg (mul_nonneg hd0 hNR.le),
        Real.mul_rpow hqR.le (by positivity),mul_comm δ]
    rw [intervalIntegral.integral_congr hEq,intervalIntegral.integral_const_mul]
    have hs := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ => (1+v)^(-t)) (a:=0) (b:=D) hNR.ne'
    rw [hs,smul_eq_mul,mul_zero,← mul_assoc]
    have hadd := intervalIntegral.integral_comp_add_left
      (f := fun v : ℝ => v^(-t)) (a := (0:ℝ)) (b := (N:ℝ)*D) (1:ℝ)
    rw [add_zero] at hadd
    rw [hadd]
  rw [hpos]
  have h1 : (1:ℝ)≤1+N*D := by linarith [mul_nonneg hNR.le hD]
  rw [intervalIntegral.integral_of_le h1]
  have hi : (∫ v in Ioc (1:ℝ) (1+N*D), v^(-t)) ≤
      ∫ v in Ioi (1:ℝ), v^(-t) :=
    setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with v hv
          exact rpow_nonneg (zero_lt_one.trans hv).le _)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  calc
    _ ≤ 2*((q:ℝ)^(-t)*(N:ℝ)⁻¹*(∫ v in Ioi (1:ℝ), v^(-t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow]
      have hs : -t+1 = -(t-1) := by ring
      rw [hs,div_neg,← neg_div,neg_neg]
      ring

/-- Exact phase times model-cube center separation; the coefficient is the
same primitive complete sum appearing in the global singular series. -/
theorem smoothMajorModel_phase_factor (N q : ℕ) [NeZero q]
    (α y c δ : ℝ) (a : ZMod q) :
    smoothCircleChar (-(N:ℝ)*(c+δ))*(smoothMajorModel q α y (δ*N) a)^3 =
      (smoothCircleChar (-(N:ℝ)*c)*(smoothModulusWave q α y a)^3) *
        ((smoothArchWave α (δ*N))^3 * smoothArchAngular (-2*Real.pi*N*δ) 1) := by
  have hphase : smoothCircleChar (-(N:ℝ)*(c+δ)) =
      smoothCircleChar (-(N:ℝ)*c) * smoothArchAngular (-2*Real.pi*N*δ) 1 := by
    unfold smoothCircleChar smoothArchAngular
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hphase,smoothMajorModel,mul_pow]
  ring

private theorem smoothArchWave_continuous {α : ℝ} (ha : 0<α) :
    Continuous (smoothArchWave α) := by
  have hc : Continuous (𝓕 (smoothArchDensity α)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (smoothArchDensity_integrable ha)
  simpa only [Function.comp_def,← smoothArchWave_eq_fourier] using hc.comp continuous_neg

/-- The associated coefficient includes the exact negative target
phase, not only the modulus of the wave. -/
def smoothMajorComplexCoefficient (N q : ℕ) [NeZero q] (α y c : ℝ) (a : ZMod q) : ℂ :=
  smoothCircleChar (-(N:ℝ)*c)*(smoothModulusWave q α y a)^3

/-- Per-arc conclusion of §8.1 on the actual centered interval. This
uses only the true pointwise approximation, not an assumed integral
bound. The two errors charge the cubic approximation and the proved
archimedean truncation separately. -/
theorem smoothMajor_centered_arc_error {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q : ℕ) [NeZero q] (α y c D U K : ℝ),
        0<N → 0<α → α≤1 → 0<D → 0≤U → U≤1 → 0≤K →
        1< -(3*(1-2*α+ε)) → ∀ a : ZMod q, IsUnit a →
      (∀ δ ∈ Icc (-D/(N:ℝ)) (D/(N:ℝ)),
        ‖smoothMajorNormalizedWave N y (c+δ) - smoothMajorModel q α y (δ*N) a‖ ≤
          K*U*smoothMajorHeight N q δ^(1-2*α+ε)) →
      ‖(∫ δ in Icc (-D/(N:ℝ)) (D/(N:ℝ)),
          smoothCircleChar (-(N:ℝ)*(c+δ))*(smoothMajorNormalizedWave N y (c+δ))^3) -
        smoothMajorComplexCoefficient N q α y c a * ((N:ℂ)⁻¹ *
           (threeSmoothArchGamma α : ℂ))‖ ≤
        (3*(C+K)^2*K)*U *
          (2*(q:ℝ)^(3*(1-2*α+ε))/(N:ℝ)/(-(3*(1-2*α+ε))-1)) +
        ‖smoothMajorComplexCoefficient N q α y c a‖ *
          ((N:ℝ)⁻¹*(2000*D^(1-3*α)/(3*α-1))) := by
  obtain ⟨C,hC,hcube⟩ := smoothMajor_normalized_cubic_error he
  refine ⟨C,hC,?_⟩
  intro N q _ α y c D U K hN ha ha1 hD hU hU1 hK ht a hu happ
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  let t := -(3*(1-2*α+ε))
  let B := (3*(C+K)^2*K)*U
  have hB : 0≤B := by dsimp [B]; positivity
  let S := Icc (-D/(N:ℝ)) (D/(N:ℝ))
  let A (δ : ℝ) := smoothCircleChar (-(N:ℝ)*(c+δ))*(smoothMajorNormalizedWave N y (c+δ))^3
  let M (δ : ℝ) := smoothCircleChar (-(N:ℝ)*(c+δ))*(smoothMajorModel q α y (δ*N) a)^3
  let T (δ : ℝ) := smoothMajorHeight N q δ^(-t)
  let scale := smoothMajorComplexCoefficient N q α y c a
  let main := scale*((N:ℂ)⁻¹ * (threeSmoothArchGamma α:ℂ))
  have hA0 : Continuous A := by
    have hW := continuous_smoothCircleWave N y
    unfold A smoothCircleChar smoothMajorNormalizedWave
    fun_prop
  have hM0 : Continuous M := by
    have hW := smoothArchWave_continuous ha
    unfold M smoothCircleChar smoothMajorModel
    fun_prop
  have hT0 : Continuous T := by
    have hg : Continuous (smoothMajorHeight N q) := by unfold smoothMajorHeight; fun_prop
    apply hg.rpow_const
    intro δ
    left
    have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    unfold smoothMajorHeight
    positivity
  have hA : IntegrableOn A S := hA0.continuousOn.integrableOn_Icc
  have hM : IntegrableOn M S := hM0.continuousOn.integrableOn_Icc
  have hT : IntegrableOn T S := hT0.continuousOn.integrableOn_Icc
  have hcubic (δ : ℝ) (hδ : δ∈S) : ‖A δ-M δ‖≤B*T δ := by
    have hh := hcube N q α y (c+δ) δ U K ha ha1 hU hU1 hK a hu (happ δ hδ)
    simpa only [A,M,B,T,t,neg_neg] using hh
  have first : ‖(∫ δ in S, A δ)-(∫ δ in S, M δ)‖ ≤ B*(2*(q:ℝ)^(-t)/(N:ℝ)/(t-1)) := by
    rw [← integral_sub hA hM]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm := setIntegral_mono_on (hA.sub hM).norm (hT.const_mul B)
      (show MeasurableSet S from measurableSet_Icc) hcubic
    rw [integral_const_mul] at hm
    have hi := smoothMajorHeight_integral_le hN (Nat.pos_of_ne_zero (NeZero.ne q))
      (D := D/(N:ℝ)) (t := t) (div_nonneg hD.le hNR.le) ht
    have hs : Icc (-(D/(N:ℝ))) (D/(N:ℝ)) = S := by simp only [S,neg_div]
    rw [hs] at hi
    exact hm.trans (mul_le_mul_of_nonneg_left hi hB)
  have second : ‖(∫ δ in S, M δ)-main‖ ≤
      ‖scale‖*((N:ℝ)⁻¹*(2000*D^(1-3*α)/(3*α-1))) := by
    have hMphase (δ : ℝ) : M δ = scale *
        ((smoothArchWave α (δ*N))^3*smoothArchAngular (-2*Real.pi*N*δ) 1) :=
      smoothMajorModel_phase_factor N q α y c δ a
    simp_rw [hMphase]
    dsimp only [main]
    rw [integral_const_mul,← mul_sub,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hγ := smoothArch_scaled_truncation_error_gamma (by linarith : 2/3<α) ha1 hD hNR
    simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,S] using hγ
  change ‖(∫ δ in S, A δ)-main‖ ≤ _
  calc
    _ = ‖((∫ δ in S, A δ)-(∫ δ in S, M δ))+((∫ δ in S, M δ)-main)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by simpa only [B,t,neg_neg,scale] using add_le_add first second)


end
end Patience.Sharp
