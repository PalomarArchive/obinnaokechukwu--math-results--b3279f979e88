module
public import Patience.ButsonMinorMomentDensity
public import Patience.ButsonMinorMomentLow

/-! The low-value contribution to Theorem 2.3 is unconditional at fixed
sufficiently large logarithmic cutoff exponent. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The degree-one low-value integral, at the source threshold N^(-c).
Only the high-value contribution requires the separated-value argument. -/
theorem smoothMomentLow_polylog_eventual {κ : ℕ} (hκ : 4≤κ) (c : ℝ)
    (hexp : 4/(κ:ℝ)≤(9:ℝ)/10*c) :
    ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      (∫ θ in smoothMomentLow N y ((N:ℝ)^(-c)), ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
        ((friables N y).card : ℝ)^((29:ℝ)/10) / N := by
  filter_upwards [eventually_gt_atTop (0:ℕ), friables_polylog_power_lower hκ] with N hN hΨ
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  refine smoothMomentLow_source_scale_of_density N (saddleCutoff κ N) _ hN
    (Real.rpow_nonneg hNp.le _) ?_
  calc
    (N:ℝ)*((N:ℝ)^(-c))^((9:ℝ)/10) = (N:ℝ)^((1:ℝ))* (N:ℝ)^(-c*((9:ℝ)/10)) := by
      rw [Real.rpow_one, ← Real.rpow_mul hNp.le]
    _ = (N:ℝ)^(1-(9:ℝ)/10*c) := by
      rw [← Real.rpow_add hNp]
      congr 1
      ring
    _ ≤ (N:ℝ)^(1-4/(κ:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    _ ≤ (friables N (saddleCutoff κ N)).card := hΨ

end
end Patience.Sharp
