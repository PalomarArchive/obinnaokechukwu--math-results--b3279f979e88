module
public import Patience.ButsonMinorMomentHarperModerateCount
public import Patience.ButsonMinorMomentHarperHighCount
public import Patience.ButsonAnalyticArcAssembly

/-! Degree-one Drappeau–Shao Theorem 2.3 at p=29/10.
Only the separate, explicit source major pointwise decay remains
as a mathematical hypothesis in this assembly. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set MeasureTheory
noncomputable section

/-- Actual separated-value estimate on the entire source
large-value band. Moderate amplitude is unconditional, and
the only high-amplitude premise is literal major pointwise decay. -/
theorem smoothMomentSpacedCount_of_major_decay {κ : ℕ} (hκ : 256≤κ)
    {D : ℝ} (hD : 0≤D) (hmajor : SmoothMomentMajorDecay κ D) :
    ∃ C : ℝ, 0≤C ∧ SmoothMomentSpacedCount κ ((1:ℝ)/10000) C := by
  obtain ⟨A,hA,hModerate⟩ := harperModerate_spaced_count_eventual hκ
  obtain ⟨B,hB,hHigh⟩ := harperHigh_spaced_count_of_major_decay hκ hD hmajor
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hModerate,hHigh] with X hModerate hHigh
  dsimp only
  intro v hv T hT hSep
  have hv' : (X:ℝ)^(-(1:ℝ)/10000)≤v := by simpa only [neg_div] using hv.1
  have hv0 : 0≤v := (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) X) _).trans hv'
  by_cases h : v≤(log (X:ℝ))^(-(16:ℝ))
  · exact (hModerate v hv' h T hT hSep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (rpow_nonneg hv0 _))
  · exact (hHigh v hv' (le_of_not_ge h) hv.2 T hT hSep).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (rpow_nonneg hv0 _))

/-- The genuine uniform 29/10 mean-value estimate, conditional
only on (2.5) in the actual degree-one fixed polylog regime. -/
theorem smoothSourceMomentEstimate_29_of_major_decay {κ : ℕ} (hκ : 45000≤κ)
    {D : ℝ} (hD : 0≤D) (hmajor : SmoothMomentMajorDecay κ D) :
    ∃ C : ℝ, 0<C ∧ SmoothSourceMomentEstimate κ C := by
  obtain ⟨C,hC,hsp⟩ := smoothMomentSpacedCount_of_major_decay (show 256≤κ by omega) hD hmajor
  let B := (1:ℝ)+((58:ℝ)/9)*(4*C)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  have hk : (45000:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have hExp : 4/(κ:ℝ)≤(9:ℝ)/10*((1:ℝ)/10000) := by
    apply (div_le_iff₀ hk0).2
    linarith
  exact smoothCircleMoment_of_spaced_count (show 4≤κ by omega)
    (show (0:ℝ)<1/10000 by norm_num) hC hExp hsp

end
end Patience.Sharp
