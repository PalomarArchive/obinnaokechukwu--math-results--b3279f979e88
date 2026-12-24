module
public import Patience.ButsonMinorMomentPacking
public import Patience.ButsonMinorMomentReduce

/-! Exact conditional reduction to the genuine spaced-count estimate
in Drappeau–Shao Proposition 6.2, on actual degree-one phase sets. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The outstanding quantitative input: actual large values of the
friable wave on circularly separated phases. The exponent 49/20 is
the fixed permissible relaxation needed for this source specialization. -/
def SmoothMomentSpacedCount (κ : ℕ) (c C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, let y := saddleCutoff κ N
    ∀ v ∈ Icc ((N:ℝ)^(-c)) 1, ∀ T : Finset ℝ,
      (T : Set ℝ) ⊆ smoothMomentHigh N y v →
      (∀ ⦃x z : ℝ⦄, x∈T → z∈T → x≠z → (1:ℝ)/N ≤ ‖((x-z:ℝ):AddCircle (1:ℝ))‖) →
      (T.card:ℝ) ≤ C*v^(-(49:ℝ)/20)

/-- The genuine form of the source separated-value proposition suffices for
the exact 29/10 moment; no other estimate is left in the §6 reduction. -/
theorem smoothCircleMoment_of_spaced_count {κ : ℕ} (hκ : 4≤κ) {c C : ℝ}
    (hc : 0<c) (hC : 0≤C) (hexp : 4/(κ:ℝ)≤(9:ℝ)/10*c)
    (hspaced : SmoothMomentSpacedCount κ c C) :
    ∀ᶠ N : ℕ in atTop, let y := saddleCutoff κ N
      (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
        (1+((58:ℝ)/9)*(4*C))*((friables N y).card : ℝ)^((29:ℝ)/10)/N := by
  refine smoothCircleMoment_of_high_distribution hκ hc (by positivity) hexp ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hspaced] with N hN hS
  change ∀ v ∈ Icc ((N:ℝ)^(-c)) 1,
    (volume : Measure ℝ).real (smoothMomentHigh N (saddleCutoff κ N) v) ≤
      (4*C)*v^(-(49:ℝ)/20)/N
  intro v hv
  have H := smoothMomentHigh_measure_of_spaced_card hN (hS v hv)
  simpa only [mul_assoc] using H

end
end Patience.Sharp
