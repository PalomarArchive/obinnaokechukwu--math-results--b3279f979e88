module

public import PositiveSquareEnergy.CutSide
public import PositiveSquareEnergy.Attachments
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Gluing bounds for a bipartite interior

The two clauses of `lem:glue` use the induced sides on insert u U and
univ ∖ U. The retained side may consist of u alone.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

/-- The small-side estimate `eq:tiny` for all graphs in the given universe. -/
def TinyGluing : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (U : Finset V), CutSide G u U → (G.induce (↑U : Set V)).IsBipartite →
    (insert u U).card ≤ 4 →
    attachmentInf (G.induce (↑(univ \ U) : Set V)) +
      ((G.induce (↑(insert u U) : Set V)).edgeFinset.card : ℝ) ≤ attachmentInf G

/-- The cycle-side estimate `eq:glue` for all simple cycle lengths. -/
def CycleGluing : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (U : Finset V), CutSide G u U → (G.induce (↑U : Set V)).IsBipartite →
    ∀ (ℓ : ℕ), 3 ≤ ℓ → (cycleGraph ℓ ≃g G.induce (↑(insert u U) : Set V)) →
    attachmentInf (G.induce (↑(univ \ U) : Set V)) + (ℓ : ℝ) - 2 / 5 ≤ attachmentInf G

end PositiveSquareEnergy
