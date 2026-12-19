module

public import PositiveSquareEnergy.GapSets
public import PositiveSquareEnergy.TwoCycleBound

@[expose] public section

/-!
# Sharp gap for connected graphs with exactly two simple cycles

Every member has a strictly larger gap than the limit of the two-pentagon
family. The common limit is the infimum in the second part of `prop:two`.
-/

namespace PositiveSquareEnergy

universe u

theorem sInf_twoCycleGaps : sInf twoCycleGaps.{u} = 5 - 2 * Real.sqrt 5 := by
  refine le_antisymm sInf_twoCycleGaps_le (le_csInf twoCycleGaps_nonempty ?_)
  rintro _ ⟨V, f, d, G, a, hc, h, rfl⟩
  exact (h.gap_gt hc).le

end PositiveSquareEnergy
