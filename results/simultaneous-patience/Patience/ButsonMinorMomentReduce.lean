module
public import Patience.ButsonMinorMomentCutoff
public import Patience.ButsonMinorMomentHigh

/-! Exact high/low assembly of Drappeau–Shao §6.1–§6.2 for the
actual degree-one 29/10 moment; only a level-set estimate remains. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

/-- The literal large-value measure input, with the fixed exponent supplied
by the source argument when the saddle lies sufficiently close to one.
This proposition is not itself asserted as a theorem. -/
def SmoothMomentHighDistribution (κ : ℕ) (c C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, let y := saddleCutoff κ N
    ∀ v ∈ Icc ((N:ℝ)^(-c)) 1,
      (volume : Measure ℝ).real (smoothMomentHigh N y v) ≤ C*v^(-(49:ℝ)/20)/N

/-- The polylogarithmic smoothness specialization of the source moment
reduces to the quantitative high-value distribution. No independent
density or low-moment hypothesis remains. -/
theorem smoothCircleMoment_of_high_distribution {κ : ℕ} (hκ : 4≤κ) {c C : ℝ}
    (hc : 0<c) (hC : 0≤C) (hexp : 4/(κ:ℝ)≤(9:ℝ)/10*c)
    (hhigh : SmoothMomentHighDistribution κ c C) :
    ∀ᶠ N : ℕ in atTop, let y := saddleCutoff κ N
      (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
        (1+((58:ℝ)/9)*C)*((friables N y).card : ℝ)^((29:ℝ)/10)/N := by
  filter_upwards [eventually_gt_atTop (0:ℕ), smoothMomentLow_polylog_eventual hκ c hexp, hhigh]
    with N hN hlo hhi
  let y := saddleCutoff κ N
  let γ := (N:ℝ)^(-c)
  let s := Ico (0:ℝ) 1
  let S := smoothMomentHigh N y γ
  let L := smoothMomentLow N y γ
  let f : ℝ → ℝ := fun θ => ‖smoothCircleWave N y θ‖^((29:ℝ)/10)
  let P : ℝ := (friables N y).card
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hγ : 0<γ := Real.rpow_pos_of_pos hN' _
  have hγ1 : γ≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hS : S ⊆ s := inter_subset_left
  have hL : L ⊆ s := inter_subset_left
  have hsc : s \ S ⊆ L := by
    rintro θ ⟨hθ,hno⟩
    refine ⟨hθ,?_⟩
    change ‖smoothCircleWave N y θ‖ ≤ γ*(friables N y).card
    by_contra! hp
    exact hno ⟨hθ,hp.le⟩
  have hf : Continuous f :=
    (continuous_smoothCircleWave N y).norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hfi : IntegrableOn f s := hf.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he : (∫ θ in s, f θ) = (∫ θ in S, f θ) + (∫ θ in s \ S, f θ) := by
    rw [setIntegral_sdiff (measurableSet_smoothMomentHigh N y γ) hfi hS]
    ring
  have hh := smoothMomentHigh_integral_of_distribution hN y γ C hγ hγ1 hC hhi
  have hl : (∫ θ in s \ S, f θ) ≤ P^((29:ℝ)/10) / N :=
    (setIntegral_mono_set (hfi.mono_set hL)
      (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
      (Filter.Eventually.of_forall hsc)).trans hlo
  change (∫ θ in s, f θ) ≤ (1+((58:ℝ)/9)*C)*P^((29:ℝ)/10)/N
  rw [he]
  have hh' : (∫ θ in S, f θ) ≤ (58:ℝ)/9 * C * P^((29:ℝ)/10) / N := hh
  calc
    _ ≤ (58:ℝ)/9 * C * P^((29:ℝ)/10) / N + P^((29:ℝ)/10) / N :=
      add_le_add hh' hl
    _ = _ := by ring

end
end Patience.Sharp
