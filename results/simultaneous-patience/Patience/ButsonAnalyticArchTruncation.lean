module
public import Patience.ButsonAnalyticInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Degree-one truncated singular integral, source Lemma 8.7

The decay is the previously formalized Lemma 4.1. The whole-line integral
is the actual singular integral of (8.1); the bound is obtained by
integrating the absolute cubic decay on the two omitted half-lines. -/

@[expose] public section
namespace Patience.Sharp
open Set Real MeasureTheory
open scoped Interval
noncomputable section

def smoothArchSingularIntegrand (α t : ℝ) : ℂ :=
  smoothArchWave α t ^ 3 * smoothArchAngular (-2*Real.pi*t) 1

private theorem norm_archPhase_le {α t : ℝ} (ha : 0<α) (ha1 : α≤1) (ht : 0 < |t|) :
    ‖smoothArchSingularIntegrand α t‖ ≤ 1000*|t|^(-3*α) := by
  have hd := smoothArchWave_decay ha ha1 t
  have hp : (1+|t|)^(-α) ≤ |t|^(-α) :=
    rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  calc
    ‖smoothArchSingularIntegrand α t‖ = ‖smoothArchWave α t‖^3 := by
      simp only [smoothArchSingularIntegrand,norm_mul,norm_pow,norm_smoothArchAngular,mul_one]
    _ ≤ (10*|t|^(-α))^3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left hp (by norm_num))) 3
    _ = _ := by
      rw [mul_pow,← rpow_natCast (|t|^(-α)) 3,← rpow_mul ht.le]
      norm_num
      congr 1
      ring

private theorem abs_power_tails {α D : ℝ} (ha : 1/3<α) (hD : 0<D) :
    IntegrableOn (fun t : ℝ => 1000*|t|^(-3*α)) (Icc (-D) D)ᶜ ∧
      (∫ t : ℝ in (Icc (-D) D)ᶜ, 1000*|t|^(-3*α)) =
        2000*D^(1-3*α)/(3*α-1) := by
  let f (t : ℝ) := 1000*t^(-3*α)
  let g (t : ℝ) := 1000*|t|^(-3*α)
  have hset : (Icc (-D) D)ᶜ = Iio (-D) ∪ Ioi D := by
    ext t
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi]
    rw [not_and_or, not_le, not_le]

  have hneg : (fun t : ℝ => -t) ⁻¹' Ioi D = Iio (-D) := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  have hplus : IntegrableOn f (Ioi D) := (integrableOn_Ioi_rpow_of_lt (by linarith) hD).const_mul _
  have hminus : IntegrableOn (fun t : ℝ => f (-t)) (Iio (-D)) := by
    rw [← hneg]
    exact (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hplus
  have hgp (t : ℝ) (ht : t ∈ Ioi D) : f t = g t :=
    (congrArg (fun x : ℝ => 1000*x^(-3*α)) (abs_of_pos (hD.trans ht))).symm
  have hgn (t : ℝ) (ht : t ∈ Iio (-D)) : f (-t) = g t := by
    have hz : t<0 := lt_trans ht (by linarith)
    exact (congrArg (fun x : ℝ => 1000*x^(-3*α)) (abs_of_neg hz)).symm
  have hiP := hplus.congr_fun hgp measurableSet_Ioi
  have hiM := hminus.congr_fun hgn measurableSet_Iio
  have hd : Disjoint (Iio (-D)) (Ioi D) := disjoint_left.mpr (fun _ h1 h2 => by
    have h1' : _ < -D := h1
    have h2' : D < _ := h2
    linarith)
  change IntegrableOn g (Icc (-D) D)ᶜ ∧ (∫ t in (Icc (-D) D)ᶜ, g t) = _
  rw [hset]
  refine ⟨hiM.union hiP,?_⟩
  rw [setIntegral_union hd measurableSet_Ioi hiM hiP,
    setIntegral_congr_fun measurableSet_Iio (fun t ht => (hgn t ht).symm),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hgp t ht).symm),
    ← hneg, (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f]
  unfold f
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hD,
    show -3*α+1=1-3*α by ring]
  have h0 : 3*α-1 ≠ 0 := by linarith
  have h1 : 1-3*α ≠ 0 := by linarith
  field_simp
  ring

/-- The actual tail after truncating the source singular integral
to a centered interval. No unproved source estimate is needed. -/
theorem smoothArch_truncation_error {α D : ℝ} (ha : 1/3<α) (ha1 : α≤1) (hD : 0<D) :
    ‖(∫ t in Icc (-D) D, smoothArchSingularIntegrand α t) - ∫ t : ℝ, smoothArchSingularIntegrand α t‖ ≤
      2000*D^(1-3*α)/(3*α-1) := by
  have hi : Integrable (smoothArchSingularIntegrand α) := smoothArch_singular_integrable ha ha1
  have hcomp := setIntegral_compl (s := Icc (-D) D) measurableSet_Icc hi
  rw [← norm_sub_rev,← hcomp]
  obtain ⟨hdom,he⟩ := abs_power_tails ha hD
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← he]
  refine setIntegral_mono_on hi.norm.integrableOn hdom measurableSet_Icc.compl (fun t ht => ?_)
  have ht0 : t≠0 := by
    intro hh
    subst t
    exact ht ⟨by linarith, hD.le⟩
  exact norm_archPhase_le (by linarith) ha1 (abs_pos.mpr ht0)

/-- Lemma 8.7 with the literal scaled phase, at x=N and k=1.
For a fixed compact interval above 1/3 the displayed coefficient is
uniformly bounded. -/
theorem smoothArch_scaled_truncation_error {α D N : ℝ}
    (ha : 1/3<α) (ha1 : α≤1) (hD : 0<D) (hN : 0<N) :
    ‖(∫ δ in Icc (-D/N) (D/N),
       smoothArchWave α (δ*N)^3 * smoothArchAngular (-2*Real.pi*N*δ) 1) -
      (N⁻¹:ℝ) • (∫ t : ℝ, smoothArchSingularIntegrand α t)‖ ≤
      N⁻¹ * (2000*D^(1-3*α)/(3*α-1)) := by
  have hb : -D/N ≤ D/N := div_le_div_of_nonneg_right (by linarith) hN.le
  have hb' : -D≤D := by linarith
  have hscale :
      (∫ δ in Icc (-D/N) (D/N),
       smoothArchWave α (δ*N)^3 * smoothArchAngular (-2*Real.pi*N*δ) 1) =
      (N⁻¹:ℝ) • (∫ t in Icc (-D) D, smoothArchSingularIntegrand α t) := by
    have he (δ : ℝ) : smoothArchWave α (δ*N)^3 * smoothArchAngular (-2*Real.pi*N*δ) 1 =
        smoothArchSingularIntegrand α (N*δ) := by
      unfold smoothArchSingularIntegrand
      rw [mul_comm δ N]
      congr 2
      ring
    simp_rw [he]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_mul_left (smoothArchSingularIntegrand α) hN.ne']
    have hn (z : ℝ) : N*(z/N)=z := by field_simp
    rw [hn, hn, intervalIntegral.integral_of_le hb', ← integral_Icc_eq_integral_Ioc]
  rw [hscale,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  exact mul_le_mul_of_nonneg_left (smoothArch_truncation_error ha ha1 hD) (inv_nonneg.mpr hN.le)

/-- The same scaled estimate with the source main term evaluated. -/
theorem smoothArch_scaled_truncation_error_gamma {α D N : ℝ}
    (ha : 2/3<α) (ha1 : α≤1) (hD : 0<D) (hN : 0<N) :
    ‖(∫ δ in Icc (-D/N) (D/N),
       smoothArchWave α (δ*N)^3 * smoothArchAngular (-2*Real.pi*N*δ) 1) -
      (N⁻¹:ℝ) • (threeSmoothArchGamma α : ℂ)‖ ≤
      N⁻¹ * (2000*D^(1-3*α)/(3*α-1)) := by
  have he : (∫ t : ℝ, smoothArchSingularIntegrand α t) = (threeSmoothArchGamma α : ℂ) :=
    smoothArch_singular_eq_gamma ha ha1
  rw [← he]
  exact smoothArch_scaled_truncation_error (by linarith) ha1 hD hN


end
end Patience.Sharp
