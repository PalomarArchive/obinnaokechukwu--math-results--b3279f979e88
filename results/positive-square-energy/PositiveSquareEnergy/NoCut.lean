module

public import PositiveSquareEnergy.RankTwoCut
public import PositiveSquareEnergy.HighRankCut
public import PositiveSquareEnergy.Diamond

@[expose] public section

/-!
# Reducing the strong gap to the two gluing inequalities

The minimal counterexample in `lem:nocut` cannot have a disconnected
vertex deletion. Combining this with the rank exclusions and the diamond
comparison leaves precisely the two clauses of `lem:glue`.
-/

namespace PositiveSquareEnergy

universe u

theorem MinimalCounterexample.deletionsConnected_of_gluing
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : MinimalCounterexample G) (ht : TinyGluing.{u}) (hg : CycleGluing.{u}) :
    DeletionsConnected G := by
  by_contra hd
  obtain ⟨u, U, h⟩ := hm.exists_smallCutSide hd
  have hn := hm.manyEdges
  by_cases hk : G.edgeFinset.card + 1 - Fintype.card V = 2
  · exact h.not_rank_two hm hg hk
  · exact h.not_high_rank hm ht (by omega)

theorem strongGap_of_gluing (ht : TinyGluing.{u}) (hg : CycleGluing.{u}) :
    StrongGap.{u} := by
  refine strongGap_of_unicyclicBounds_of_noCut_of_diamondBound unicyclicBounds
    ?_ (diamondBound_of_tinyGluing ht)
  intro V fv dv G da hm
  exact hm.deletionsConnected_of_gluing ht hg

end PositiveSquareEnergy
