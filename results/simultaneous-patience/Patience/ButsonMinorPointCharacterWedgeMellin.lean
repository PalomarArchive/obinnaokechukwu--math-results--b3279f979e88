module
public import Patience.ButsonMinorPointCharacterWedgeGrowth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Function.Floor

/-! # Half-plane Mellin continuation for the true character L-function

Montgomery–Vaughan Lemma 10.15, with x=1 in its partial summation
identity. This is enough for the bounded-right-strip disk estimate
used in Lemma 11.1.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Finset MeasureTheory Real Set
open scoped Topology
noncomputable section

private def wedgeCharacterPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, χ (k:ZMod q)

private def wedgeCharacterIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  wedgeCharacterPrefix χ t*Complex.exp (-((s+1)*(Real.log t:ℂ)))

private def wedgeCharacterMellin {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s*∫ t in Ioi (1:ℝ),wedgeCharacterIntegrand χ s t

private theorem wedgePrefix_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (wedgeCharacterPrefix χ) := by
  exact measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k:ZMod q))
    |>.comp Nat.measurable_floor

private theorem wedgeIntegrand_exp_norm {t : ℝ} (ht : 0<t) (s : ℂ) :
    ‖Complex.exp (-((s+1)*(Real.log t:ℂ)))‖=t^(-(s.re+1)) := by
  rw [Complex.norm_exp,rpow_def_of_pos ht]
  congr 1
  simp only [Complex.neg_re,Complex.mul_re,Complex.add_re,Complex.one_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

private theorem wedgeIntegrand_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Measurable (wedgeCharacterIntegrand χ s) := by
  unfold wedgeCharacterIntegrand
  exact (wedgePrefix_measurable χ).mul (by fun_prop)

private theorem wedgeIntegrand_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} {t : ℝ} (ht : 1<t) :
    ‖wedgeCharacterIntegrand χ s t‖≤((q:ℝ)+1)*t^(-(s.re+1)) := by
  unfold wedgeCharacterIntegrand
  rw [norm_mul,wedgeIntegrand_exp_norm (by linarith)]
  exact mul_le_mul_of_nonneg_right (smoothCharacterPrefix_norm_le_level χ hχ _)
    (rpow_nonneg (by linarith) _)

private theorem wedgeIntegrand_integrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (wedgeCharacterIntegrand χ s) (Ioi (1:ℝ)) := by
  have hpow := integrableOn_Ioi_rpow_of_lt
    (show -(s.re+1)< -1 by linarith) (show (0:ℝ)<1 by norm_num)
  refine (hpow.const_mul ((q:ℝ)+1)).mono' (wedgeIntegrand_measurable χ s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact wedgeIntegrand_norm_le χ hχ (mem_Ioi.mp ht)

private theorem wedgeMellin_differentiableAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (wedgeCharacterMellin χ) s := by
  let μ : Measure ℝ := volume.restrict (Ioi 1)
  let e := s.re/4
  let U := {z : ℂ | 2*e<z.re}
  let G (z : ℂ) (t : ℝ) := (- (Real.log t:ℂ))*wedgeCharacterIntegrand χ z t
  let B (t : ℝ) := (((q:ℝ)+1)/e)*t^(-1-e)
  have he : 0<e := by unfold e; positivity
  have hU : U∈𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 2*e<s.re by unfold e; linarith)
  have hB : Integrable B μ :=
    (integrableOn_Ioi_rpow_of_lt (show -1-e< -1 by linarith)
      (show (0:ℝ)<1 by norm_num)).const_mul _
  have hGm : AEStronglyMeasurable (G s) μ := by
    unfold G
    exact ((show Measurable (fun t : ℝ => -(Real.log t:ℂ)) by fun_prop).mul
      (wedgeIntegrand_measurable χ s)).aestronglyMeasurable
  have hGd (t : ℝ) (z : ℂ) :
      HasDerivAt (fun z => wedgeCharacterIntegrand χ z t) (G z t) z := by
    have hl : HasDerivAt (fun z : ℂ => -((z+1)*(Real.log t:ℂ))) (-(Real.log t:ℂ)) z := by
      have h := (((hasDerivAt_id z).add_const 1).mul_const (Real.log t:ℂ)).neg
      simp only [id_eq,one_mul] at h
      convert h using 1
    have hh := hl.cexp.const_mul (wedgeCharacterPrefix χ t)
    change HasDerivAt (fun z => wedgeCharacterPrefix χ t*cexp (-((z+1)*(Real.log t:ℂ)))) (G z t) z
    convert hh using 1
    unfold G wedgeCharacterIntegrand
    ring
  have hGb : ∀ᵐ t ∂μ, ∀ z∈U, ‖G z t‖≤B t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht z hz
    have ht₁ : 1<t := mem_Ioi.mp ht
    have h0 : 0<t := by linarith
    have hz' : 2*e<z.re := hz
    have hlog : 0≤Real.log t := log_nonneg ht₁.le
    unfold G
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    calc
      _ ≤ (t^e/e)*(((q:ℝ)+1)*t^(-(z.re+1))) :=
        mul_le_mul (log_le_rpow_div h0.le he) (wedgeIntegrand_norm_le χ hχ ht₁)
          (norm_nonneg _) (by positivity)
      _ = (((q:ℝ)+1)/e)*t^(e-(z.re+1)) := by
        rw [sub_eq_add_neg,rpow_add h0]
        ring
      _ ≤ B t := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le ht₁.le (by linarith)) (by positivity)
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=wedgeCharacterIntegrand χ)
    hU (Filter.Eventually.of_forall fun z => (wedgeIntegrand_measurable χ z).aestronglyMeasurable)
    (wedgeIntegrand_integrable χ hχ hs) hGm hGb hB
    (Filter.Eventually.of_forall fun t z _ => hGd t z)).2
  exact differentiableAt_id.mul hDiff.differentiableAt

private theorem wedgeMellin_eq_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    wedgeCharacterMellin χ s=χ.LFunction s := by
  let U := {z : ℂ | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
  have hM : AnalyticOnNhd ℂ (wedgeCharacterMellin χ) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (wedgeMellin_differentiableAt χ hχ hz).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hEq : wedgeCharacterMellin χ =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ)<(2:ℂ).re by norm_num)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k:ZMod q)) =O[atTop]
        (fun n => (n:ℝ)^(0:ℝ)) := by
      apply Asymptotics.IsBigO.of_bound ((q:ℝ)+1)
      filter_upwards [] with n
      simpa only [rpow_zero,norm_one,mul_one] using smoothCharacterPrefix_norm_le_level χ hχ n
    rw [LSeries_eq_mul_integral _ (by norm_num : (0:ℝ)≤0)
      (by linarith : 0<z.re) (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz) hO,wedgeCharacterMellin]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0<t := by linarith [mem_Ioi.mp ht]
    unfold wedgeCharacterIntegrand wedgeCharacterPrefix
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (show (t:ℂ)≠0 by exact_mod_cast ht0.ne'),← Complex.ofReal_log ht0.le]
    congr 2
    ring
  exact hM.eqOn_of_preconnected_of_eventuallyEq hL hpre (show (2:ℂ)∈U by norm_num [U]) hEq hs

/-- Coarse polynomial growth of the actual ordinary Dirichlet L-function,
using the exact partial-summation expression on Re(s)>0. -/
theorem smoothCharacterLFunction_norm_le_mellin {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    ‖χ.LFunction s‖≤((q:ℝ)+1)*‖s‖/s.re := by
  rw [← wedgeMellin_eq_LFunction χ hχ hs,wedgeCharacterMellin,norm_mul]
  have hpow := integrableOn_Ioi_rpow_of_lt
    (show -(s.re+1)< -1 by linarith) (show (0:ℝ)<1 by norm_num)
  have hf := (wedgeIntegrand_integrable χ hχ hs).norm
  have hDom (t : ℝ) (ht : t∈Ioi (1:ℝ)) :
      ‖wedgeCharacterIntegrand χ s t‖≤((q:ℝ)+1)*t^(-(s.re+1)) :=
    wedgeIntegrand_norm_le χ hχ ht
  calc
    _ ≤ ‖s‖*(∫ t in Ioi (1:ℝ), ‖wedgeCharacterIntegrand χ s t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ ≤ ‖s‖*(∫ t in Ioi (1:ℝ), ((q:ℝ)+1)*t^(-(s.re+1))) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hf (hpow.const_mul _) measurableSet_Ioi hDom) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt
        (show -(s.re+1)< -1 by linarith) (show (0:ℝ)<1 by norm_num),one_rpow]
      rw [show -(s.re+1)+1= -s.re by ring]
      field_simp

end
end Patience.Sharp
