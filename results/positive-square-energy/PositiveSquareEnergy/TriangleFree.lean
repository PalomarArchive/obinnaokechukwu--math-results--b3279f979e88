module

public import PositiveSquareEnergy.AdjacencyRankTwo
public import PositiveSquareEnergy.TriangleFreeEquality

@[expose] public section

/-!
# The triangle-free Randić bound

For `prop:trianglefree` isolated vertices are retained in the graph.
The complete bipartite condition applies to the induced support.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- The edgeless case includes the empty vertex type. -/
theorem triangleFree_edgeless (hm : G.edgeFinset.card = 0) :
    graphPositiveEnergy G = 0 ∧ randicIndex G = 0 := by
  have hb : G.IsBipartite := by
    have he := edgeFinset_eq_empty.mp (card_eq_zero.mp hm)
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    intro i j hij
    rw [he] at hij
    exact hij.elim
  refine ⟨?_, randicIndex_eq_zero_of_card_edges_eq_zero G hm⟩
  rw [graphPositiveEnergy_of_isBipartite G hb, hm, Nat.cast_zero]

/-- The inequality of `prop:trianglefree` for every finite triangle-free graph. -/
theorem triangleFree (hf : G.CliqueFree 3) :
    Real.sqrt (graphPositiveEnergy G) ≤ randicIndex G := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm | hm
  · obtain ⟨hp, hr⟩ := triangleFree_edgeless G hm
    rw [hp, hr, Real.sqrt_zero]
  obtain ⟨hl, hu⟩ := triangleFree_sqrt_le G hf hm
  exact hl.trans hu

/-- At positive edge count, equality characterizes the complete bipartite nonisolated support. -/
theorem triangleFree_eq_iff (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) = randicIndex G ↔ HasCompleteBipartiteSupport G := by
  constructor
  · intro he
    exact completeBipartiteSupport_of_rank_le_two G hf hm (triangleFree_rank_eq_two G hf hm he).le
  · rintro ⟨r, s, hr, hs, ⟨e⟩⟩
    rw [graphPositiveEnergy_of_completeBipartiteSupport_iso G e,
      randicIndex_of_completeBipartiteSupport_iso G e hr hs]

end PositiveSquareEnergy
