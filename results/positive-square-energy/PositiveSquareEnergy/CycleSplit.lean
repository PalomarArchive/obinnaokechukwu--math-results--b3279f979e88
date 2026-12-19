module

public import PositiveSquareEnergy.CycleBridge
public import PositiveSquareEnergy.CycleVertex

@[expose] public section

/-!
# A graph with exactly two simple cycles splits into two unicyclic graphs

The alternatives expose all connectedness, edge counts and forest
deletions needed in the two phase comparisons of `prop:two`.
-/

namespace PositiveSquareEnergy.ExactlyTwoCycles

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two cycles split across a single bridge or at their common vertex. -/
theorem split (h : ExactlyTwoCycles G) (hc : G.Connected) :
    (∃ L R a b, CycleBridgeSplit G L R a b) ∨ ∃ u U, CycleVertexSplit G u U := by
  obtain ⟨E, F, hne, hsets⟩ := h
  have h : ExactlyTwoCycles G := ⟨E, F, hne, hsets⟩
  obtain ⟨x, p, hp, rfl⟩ := (hsets E).mpr (Or.inl rfl)
  obtain ⟨y, q, hq, rfl⟩ := (hsets F).mpr (Or.inr rfl)
  by_cases hm : ∃ u ∈ p.support, u ∈ q.support
  · obtain ⟨u, hu, hu'⟩ := hm
    obtain ⟨U, hs, _⟩ := h.vertex_split_of_common hc hp hq hne hu hu'
    exact Or.inr ⟨u, U, hs⟩
  push Not at hm
  obtain ⟨L, R, a, b, hs, _⟩ := h.bridge_split_of_disjoint hc hp hq hne hm
  exact Or.inl ⟨L, R, a, b, hs⟩

end PositiveSquareEnergy.ExactlyTwoCycles
