module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.Gap
public import PositiveSquareEnergy.PentagonLimit
public import PositiveSquareEnergy.GapTransport

@[expose] public section

/-!
# Witnesses and bounds for ordinary graph energy gaps

Each class contains gaps realized by actual finite graphs in the specified
vertex universe. The lifted two-pentagon family witnesses nonemptiness
and gives the common upper bound on the two infima.
-/

namespace PositiveSquareEnergy

universe u

theorem twoCycleGaps_subset : twoCycleGaps.{u} ⊆ rankAtLeastTwoGaps.{u} := by
  rintro x ⟨V, f, d, G, a, hc, h, hx⟩
  exact ⟨V, f, d, G, a, hc, (h.card_edges hc).ge, hx⟩

theorem pentagonLeavesGap_mem_twoCycleGaps (r : ℕ) :
    pentagonLeavesGap r ∈ twoCycleGaps.{u} := by
  let W := Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)
  let e : ULift.{u} W ≃ W := Equiv.ulift
  let f := SimpleGraph.Iso.comap e (pentagonLeaves r)
  refine ⟨ULift.{u} W, inferInstance, inferInstance, (pentagonLeaves r).comap e,
    inferInstance, f.connected_iff.mpr (pentagonLeaves_connected r),
    (pentagonLeaves_exactlyTwoCycles r).of_iso f.symm, ?_⟩
  rw [graphPositiveEnergy_comap_equiv, Fintype.card_congr e]
  rfl

theorem twoCycleGaps_nonempty : twoCycleGaps.{u}.Nonempty := by
  exact ⟨_, pentagonLeavesGap_mem_twoCycleGaps 0⟩

theorem rankAtLeastTwoGaps_nonempty : rankAtLeastTwoGaps.{u}.Nonempty := by
  exact twoCycleGaps_nonempty.mono twoCycleGaps_subset

theorem one_div_sixteen_lt_of_mem_rankAtLeastTwoGaps {x : ℝ} (hx : x ∈ rankAtLeastTwoGaps.{u}) :
    1 / 16 < x := by
  obtain ⟨V, f, d, G, a, hc, hm, rfl⟩ := hx
  exact lt_sub_iff_add_lt'.mpr (ordinaryGap V G hc hm)

theorem rankAtLeastTwoGaps_bddBelow : BddBelow rankAtLeastTwoGaps.{u} := by
  exact ⟨1 / 16, fun _ hx => (one_div_sixteen_lt_of_mem_rankAtLeastTwoGaps hx).le⟩

theorem twoCycleGaps_bddBelow : BddBelow twoCycleGaps.{u} := by
  exact rankAtLeastTwoGaps_bddBelow.mono twoCycleGaps_subset

theorem sInf_twoCycleGaps_le : sInf twoCycleGaps.{u} ≤ 5 - 2 * Real.sqrt 5 := by
  exact ge_of_tendsto' tendsto_pentagonLeavesGap fun r =>
    csInf_le twoCycleGaps_bddBelow (pentagonLeavesGap_mem_twoCycleGaps r)

theorem ordinaryGapInf_bounds :
    1 / 16 ≤ ordinaryGapInf.{u} ∧ ordinaryGapInf.{u} ≤ 5 - 2 * Real.sqrt 5 := by
  constructor
  · exact le_csInf rankAtLeastTwoGaps_nonempty fun _ hx =>
      (one_div_sixteen_lt_of_mem_rankAtLeastTwoGaps hx).le
  · exact (csInf_le_csInf rankAtLeastTwoGaps_bddBelow twoCycleGaps_nonempty
      twoCycleGaps_subset).trans sInf_twoCycleGaps_le

end PositiveSquareEnergy
