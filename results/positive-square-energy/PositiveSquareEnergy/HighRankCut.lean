module

public import PositiveSquareEnergy.GluingBounds
public import PositiveSquareEnergy.CutSelection
public import PositiveSquareEnergy.Triangle

@[expose] public section

/-!
# The high-rank branch of the no-cut argument

The retained side has rank at least two, so its presence forces strict
deletion loss on every vertex of the selected interior. The small-set
lemma then makes the first side eligible for the tiny comparison.
-/

namespace PositiveSquareEnergy.SmallCutSide

open Finset SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {U : Finset V}

theorem strict_deletion (h : SmallCutSide G u U) (hm : MinimalCounterexample G)
    (hr : 2 ≤ inducedRank G (univ \ U)) (v : V) (hv : v ∈ U) :
    attachmentInf G - attachmentInf (G.induce (↑(univ.erase v) : Set V)) < 1 := by
  have hsub : univ \ U ⊆ univ.erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hv), mem_univ _⟩
  have hc := h.deletions v hv
  have hm' := inducedRank_mono G ⟨u, h.toCutSide.mem_exterior⟩ hsub hc
  apply hm.strict_deletion v hc
  have horder : Fintype.card (↑(univ.erase v) : Set V) = (univ.erase v).card := Fintype.card_coe _
  rw [horder]
  unfold inducedRank at hr hm'
  omega

theorem not_high_rank (h : SmallCutSide G u U) (hm : MinimalCounterexample G)
    (ht : TinyGluing.{u}) (hk : 3 ≤ G.edgeFinset.card + 1 - Fintype.card V) : False := by
  have ha := h.toCutSide.rank_add hm.connected
  have hs := h.small
  have hr : 2 ≤ inducedRank G (univ \ U) := by omega
  obtain ⟨htree, hn⟩ := smallSet G U h.nonempty h.connected (h.strict_deletion hm hr)
  have hi := card_insert_of_notMem h.notMem
  have hl := ht V G u U h.toCutSide htree.isBipartite (by omega)
  have he := card_le_induce_edges_add_one G (h.toCutSide.connected_insert hm.connected)
  have horder : Fintype.card (↑(univ \ U) : Set V) = (univ \ U).card := Fintype.card_coe _
  have hh := hm.smaller _ (G.induce (↑(univ \ U) : Set V))
    (by rw [horder]; exact h.card_exterior_lt)
    (h.toCutSide.connected_exterior hm.connected) (by
      rw [horder]
      unfold inducedRank at hr
      omega)
  rw [horder] at hh
  have hedge : (U.card : ℝ) ≤ (G.induce (↑(insert u U) : Set V)).edgeFinset.card := by
    exact_mod_cast (show U.card ≤ (G.induce (↑(insert u U) : Set V)).edgeFinset.card by omega)
  have hsum : ((univ \ U).card : ℝ) + U.card = Fintype.card V := by
    exact_mod_cast card_exterior_add_card U
  linarith only [hm.upper, hh, hl, hedge, hsum]

end PositiveSquareEnergy.SmallCutSide
