module

public import PositiveSquareEnergy.Basic

@[expose] public section

/-!
# Two induced sides meeting at a vertex

The interior U is separated from the remaining vertices by u. The two sides
use the original labels in insert u U and univ ∖ U. Either interior may be
empty, in particular when the retained graph in the gluing argument is {u}.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*}

/-- The separation hypothesis of `lem:copies`, before the bipartite condition on the interior. -/
structure CutSide (G : SimpleGraph V) (u : V) (U : Finset V) : Prop where
  notMem : u ∉ U
  closed : ∀ v ∈ U, ∀ w, G.Adj v w → w ∈ U ∨ w = u

namespace CutSide

variable {G : SimpleGraph V} {u : V} {U : Finset V}

/-- No edge joins the two interiors. -/
theorem not_adj (h : CutSide G u U) {v w : V} (hv : v ∈ U) (hw : w ∉ U) (hne : w ≠ u) :
    ¬ G.Adj v w := by
  exact fun hadj => (h.closed _ hv _ hadj).elim hw hne

variable [Fintype V] [DecidableEq V]

theorem mem_exterior (h : CutSide G u U) : u ∈ univ \ U :=
  mem_sdiff.mpr ⟨mem_univ _, h.notMem⟩

/-- Switching the two interiors again gives a separated side at u. -/
theorem opposite (h : CutSide G u U) : CutSide G u (univ \ insert u U) := by
  refine ⟨by simp, ?_⟩
  intro v hv w hadj
  by_cases hw : w = u
  · exact Or.inr hw
  · have hv' := (mem_sdiff.mp hv).2
    have hw' : w ∉ U := by
      intro hmem
      exact hv' (mem_insert.mpr (h.closed _ hmem _ hadj.symm).symm)
    exact Or.inl (mem_sdiff.mpr ⟨mem_univ _, by simp [hw, hw']⟩)

theorem insert_opposite (h : CutSide G u U) :
    insert u (univ \ insert u U) = univ \ U := by
  ext v
  by_cases hv : v = u
  · subst v
    simp [h.notMem]
  · simp [hv]

theorem inter (h : CutSide G u U) : (insert u U) ∩ (univ \ U) = {u} := by
  ext v
  by_cases hv : v = u
  · subst v
    simp [h.notMem]
  · simp [hv]

end CutSide

end PositiveSquareEnergy
