module

public import PositiveSquareEnergy.GluingBounds
public import PositiveSquareEnergy.RankTwo

@[expose] public section

/-!
# The four-vertex diamond

The example following `lem:glue` takes the retained graph to be a
single cubic vertex. Only the first gluing inequality is needed.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

theorem exists_cubic_acyclic_erase_of_diamond {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V = 4)
    (hm : G.edgeFinset.card = 5) :
    ∃ v : V, G.degree v = 3 ∧ (G.induce (↑(univ.erase v) : Set V)).IsAcyclic := by
  have hex : ∃ v, G.degree v = 3 := by
    by_contra! h
    have hs : ∑ v, G.degree v ≤ ∑ _ : V, 2 :=
      sum_le_sum fun v _ => by
        have hd := G.degree_lt_card_verts v
        have hh := h v
        omega
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at hs
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv, ?_⟩
  have he := card_edges_erase_add_degree G v
  intro x p hp
  have hl := hp.three_le_length
  have hu := hp.isTrail.length_le_card_edgeFinset
  omega

theorem diamondBound_of_tinyGluing (ht : TinyGluing.{u}) : DiamondBound.{u} := by
  intro V fv dv G da hn hm
  obtain ⟨v, _, ha⟩ := exists_cubic_acyclic_erase_of_diamond G hn hm
  have hs : CutSide G v (univ.erase v) := by
    refine ⟨notMem_erase _ _, ?_⟩
    intro x _ y _
    by_cases h : y = v
    · exact Or.inr h
    · exact Or.inl (mem_erase.mpr ⟨h, mem_univ _⟩)
  have hi := insert_erase (mem_univ v)
  have hl := ht V G v _ hs ha.isBipartite (by rw [hi, card_univ, hn])
  have hf := attachmentInf_nonneg (G.induce (↑(univ \ univ.erase v) : Set V))
  rw [hi, ← card_filter_edgeFinset_toFinset_subset] at hl
  rw [filter_true_of_mem (fun e _ => subset_univ e.toFinset), hm] at hl
  norm_num at hl
  linarith only [hf, hl]

end PositiveSquareEnergy
