module

public import PositiveSquareEnergy.CutSide
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The two configurations in the proof of `prop:two`

The bridge case uses disjoint vertex sets. The vertex case retains the
common vertex on both sides. Acyclicity is specified on precisely the
induced subgraphs used in the determinant comparison.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two unicyclic sides joined by one edge, whose left endpoint lies on the left cycle. -/
structure CycleBridgeSplit (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V)
    (a b : V) : Prop where
  disjoint : Disjoint L R
  union : L ∪ R = univ
  left : a ∈ L
  right : b ∈ R
  adj : G.Adj a b
  cross : ∀ x ∈ L, ∀ y ∈ R, G.Adj x y → x = a ∧ y = b
  connected_left : (G.induce (L : Set V)).Connected
  connected_right : (G.induce (R : Set V)).Connected
  card_left : (G.induce (L : Set V)).edgeFinset.card = L.card
  card_right : (G.induce (R : Set V)).edgeFinset.card = R.card
  acyclic_left : (G.induce (↑(L.erase a) : Set V)).IsAcyclic

/-- Two unicyclic sides meeting at one vertex, with forests after its removal. -/
structure CycleVertexSplit (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (U : Finset V) : Prop where
  cut : CutSide G u U
  connected_left : (G.induce (↑(insert u U) : Set V)).Connected
  connected_right : (G.induce (↑(univ \ U) : Set V)).Connected
  card_left : (G.induce (↑(insert u U) : Set V)).edgeFinset.card = (insert u U).card
  card_right : (G.induce (↑(univ \ U) : Set V)).edgeFinset.card = (univ \ U).card
  acyclic_left : (G.induce (U : Set V)).IsAcyclic
  acyclic_right : (G.induce (↑((univ \ U).erase u) : Set V)).IsAcyclic

end PositiveSquareEnergy
