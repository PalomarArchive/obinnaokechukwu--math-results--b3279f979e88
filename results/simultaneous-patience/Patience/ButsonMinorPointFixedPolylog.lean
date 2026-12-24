module
public import Patience.ButsonMinorPointLog32
public import Patience.ButsonMinorMomentFouvryOutsideRelative

/-! # Unconditional fixed-polylog degree-one minor saving at chosen cutoff

Inside the wider source arcs use Harper's true-count medium-height
bound; outside use the formalized Fouvry–Tenenbaum absolute estimate
and actual density conversion. This is the precise high-polylog
specialization needed for the cubic analysis, not all cutoffs Q
in Drappeau–Shao Proposition 5.1. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Uniform actual friable wave saving on the completed minor arcs
at every Q≥(log X)^32, for fixed κ≥256. -/
theorem smoothCircleWave_minor_fixed_polylog_saving {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Q θ : ℝ, (log (X:ℝ))^32≤Q → Q≤(X:ℝ) →
        θ∈smoothMinorArcs true X Q →
        ‖smoothCircleWave X (saddleCutoff κ X) θ‖≤
          C*((friables X (saddleCutoff κ X)).card:ℝ)*Q^(-(7:ℝ)/400) := by
  obtain ⟨D,hD,hmedium⟩ := smoothCircleWave_mediumMinor_log32_saving (by omega : 8≤κ)
  let F : ℝ := 86400*(1+4*π)
  have hF : 0<F := by dsimp [F]; positivity
  refine ⟨D+F,by positivity,?_⟩
  have hl : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmedium,fouvryOutsideMajor_relative_eventual hκ,
    hl.eventually_ge_atTop (1:ℝ)] with X hmedium hBroad hlog
  intro Q θ hQ hQX hθ
  let P := ((friables X (saddleCutoff κ X)).card:ℝ)
  have hQ1 : (1:ℝ)≤Q := (one_le_pow₀ hlog).trans hQ
  have hQ0 := zero_lt_one.trans_le hQ1
  by_cases hB : θ∈smoothMajorArcs true X ((X:ℝ)^((1:ℝ)/10))
  · have hm := hmedium Q θ hQ hθ hB
    have hpow := rpow_le_rpow_of_exponent_le hQ1 (by norm_num :
      -(1:ℝ)/8≤-(7:ℝ)/400)
    refine hm.trans ((mul_le_mul_of_nonneg_left hpow (show 0≤D*P by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le)
      (by positivity : 0≤P)) (by positivity)
  · have hb := hBroad Q θ hQ0 hQX ⟨hθ.1,hB⟩
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity : 0≤P)) (by positivity))

end
end Patience.Sharp
