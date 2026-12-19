module

public import PositiveSquareEnergy.PentagonPhase
public import PositiveSquareEnergy.StrictIntegral

@[expose] public section

/-!
# Sharpness along the family of two pentagons with leaves

In `prop:two` the normalized phase at each positive parameter increases
strictly to twice the pentagon phase. Monotone convergence gives the
limit of the actual energy gaps, and strict comparison of the integrals
gives strict decrease for every pair of leaf counts.
-/

namespace PositiveSquareEnergy

open MeasureTheory Set Filter Topology Real

/-- The positive square energy of Gᵣ less its order, including the r new leaves. -/
noncomputable def pentagonLeavesGap (r : ℕ) : ℝ :=
  graphPositiveEnergy (pentagonLeaves r) -
    (Fintype.card (Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) : ℝ)

theorem strictMono_pentagonExtraPhase {t : ℝ} (ht : 0 < t) :
    StrictMono (fun r : ℕ => pentagonExtraPhase r t) := by
  intro r s hrs
  have hu : t + (r : ℝ) / t < t + (s : ℝ) / t :=
    add_lt_add_right (div_lt_div_of_pos_right (by exact_mod_cast hrs) ht) _
  have hp := pentagonP_pos ht
  have hq := pentagonQ_pos t
  apply arctan_strictMono
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  exact add_lt_add_right (div_lt_div_of_pos_left (by positivity) (by positivity) hu) _

theorem tendsto_pentagonExtraPhase_leaves {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℕ => pentagonExtraPhase r t) atTop (𝓝 (pentagonPhase t)) := by
  have hu : Tendsto (fun r : ℕ => t + (r : ℝ) / t) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left ht.le)
      (tendsto_natCast_atTop_atTop.atTop_div_const ht)
  have hq : Tendsto (fun r : ℕ => 2 * pentagonQ t / (t + (r : ℝ) / t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have hp : Tendsto (fun r : ℕ => pentagonP t + 2 * pentagonQ t / (t + (r : ℝ) / t))
      atTop (𝓝 (pentagonP t)) := by
    simpa only [add_zero] using tendsto_const_nhds (x := pentagonP t) |>.add hq
  have hr := (tendsto_const_nhds (x := (2 : ℝ))).div hp (pentagonP_pos ht).ne'
  exact (continuous_arctan.tendsto _).comp hr

theorem strictMono_graphPhase_pentagonLeaves {t : ℝ} (ht : 0 < t) :
    StrictMono (fun r : ℕ => graphPhase (pentagonLeaves r) t) := by
  intro r s hrs
  change graphPhase (pentagonLeaves r) t < graphPhase (pentagonLeaves s) t
  rw [graphPhase_pentagonLeaves r ht, graphPhase_pentagonLeaves s ht]
  exact add_lt_add_right (strictMono_pentagonExtraPhase ht hrs) _

theorem tendsto_graphPhase_pentagonLeaves {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℕ => graphPhase (pentagonLeaves r) t) atTop
      (𝓝 (2 * pentagonPhase t)) := by
  simp_rw [graphPhase_pentagonLeaves _ ht, two_mul]
  exact tendsto_const_nhds.add (tendsto_pentagonExtraPhase_leaves ht)

/-- Real monotone convergence for the weighted phase integral. -/
theorem tendsto_integral_pentagonLeaves :
    Tendsto (fun r : ℕ => ∫ t in Ioi (0 : ℝ), t * graphPhase (pentagonLeaves r) t) atTop
      (𝓝 (2 * ∫ t in Ioi (0 : ℝ), t * pentagonPhase t)) := by
  rw [← integral_const_mul]
  refine integral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Ioi 0))
    (fun r => integrableOn_mul_graphPhase (pentagonLeaves r))
    (integrableOn_mul_pentagonPhase.const_mul 2) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro r s hrs
    exact mul_le_mul_of_nonneg_left ((strictMono_graphPhase_pentagonLeaves ht).monotone hrs)
      (le_of_lt ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_left_comm]
    exact tendsto_const_nhds.mul (tendsto_graphPhase_pentagonLeaves ht)

theorem pentagonLeavesGap_eq (r : ℕ) :
    pentagonLeavesGap r =
      1 - 2 / π * ∫ t in Ioi (0 : ℝ), t * graphPhase (pentagonLeaves r) t := by
  rw [pentagonLeavesGap, graphPositiveEnergy_eq_edges_sub_integral,
    pentagonLeaves_card_edges, pentagonLeaves_card_vertices]
  push_cast
  ring

theorem strictAnti_pentagonLeavesGap : StrictAnti pentagonLeavesGap := by
  intro r s hrs
  rw [pentagonLeavesGap_eq, pentagonLeavesGap_eq]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine integral_Ioi_lt_of_forall_lt (integrableOn_mul_graphPhase (pentagonLeaves r))
    (integrableOn_mul_graphPhase (pentagonLeaves s)) ?_
  exact fun t ht => mul_lt_mul_of_pos_left (strictMono_graphPhase_pentagonLeaves ht hrs) ht

theorem tendsto_pentagonLeavesGap_deficit :
    Tendsto pentagonLeavesGap atTop (𝓝 (1 - 2 * pentagonDeficit)) := by
  rw [funext pentagonLeavesGap_eq]
  rw [← integral_mul_pentagonPhase, mul_left_comm (2 : ℝ) (2 / π)]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_integral_pentagonLeaves)

/-- The exact limiting gap in the sharpness example. -/
theorem tendsto_pentagonLeavesGap :
    Tendsto pentagonLeavesGap atTop (𝓝 (5 - 2 * Real.sqrt 5)) := by
  rw [show 5 - 2 * Real.sqrt 5 = 1 - 2 * pentagonDeficit by unfold pentagonDeficit; ring]
  exact tendsto_pentagonLeavesGap_deficit

end PositiveSquareEnergy
