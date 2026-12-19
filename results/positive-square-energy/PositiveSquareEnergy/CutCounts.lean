module

public import PositiveSquareEnergy.CutConnectivity
public import PositiveSquareEnergy.InducedRank

@[expose] public section

/-!
# Orders, edges and ranks on the two sides of a cut

Exactly one side contains each edge, while both sides contain the
distinguished vertex. These counts give the rank decomposition used in
`lem:nocut`. The inherited degree bound rules out a tree on either
nontrivial side of a minimal counterexample.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u : V} {U : Finset V}

theorem card_exterior_add_card (U : Finset V) :
    (univ \ U).card + U.card = Fintype.card V := by
  exact (card_sdiff_add_card_eq_card (subset_univ U)).trans card_univ

namespace CutSide

theorem card_insert_add_exterior (h : CutSide G u U) :
    (insert u U).card + (univ \ U).card = Fintype.card V + 1 := by
  rw [card_insert_of_notMem h.notMem]
  have := card_exterior_add_card U
  omega

variable [DecidableRel G.Adj]

theorem edge_card_add (h : CutSide G u U) :
    (G.induce (↑(insert u U) : Set V)).edgeFinset.card +
      (G.induce (↑(univ \ U) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  rw [← card_filter_edgeFinset_toFinset_subset, ← card_filter_edgeFinset_toFinset_subset]
  have he : (G.edgeFinset.filter fun e => ¬ e.toFinset ⊆ insert u U) =
      G.edgeFinset.filter fun e => e.toFinset ⊆ univ \ U := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mem_filter, Sym2.toFinset_mk_eq]
      apply and_congr_right
      intro hxy
      have ha : G.Adj x y := mem_edgeFinset.mp hxy
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_sdiff, mem_univ, true_and]
      constructor
      · intro hnot
        exact ⟨fun hx => hnot ⟨Or.inr hx, (h.closed x hx y ha).symm⟩,
          fun hy => hnot ⟨(h.closed y hy x ha.symm).symm, Or.inr hy⟩⟩
      · rintro ⟨hx, hy⟩ ⟨hxu, hyu⟩
        exact ha.ne ((hxu.resolve_right hx).trans (hyu.resolve_right hy).symm)
  rw [← he]
  exact card_filter_add_card_filter_not _

theorem degree_insert_eq (h : CutSide G u U) {v : V} (hv : v ∈ U) :
    (G.induce (↑(insert u U) : Set V)).degree ⟨v, mem_insert_of_mem hv⟩ = G.degree v := by
  have he := SimpleGraph.degree_induce_of_neighborSet_subset (G := G)
    (s := (↑(insert u U) : Set V)) (v := ⟨v, mem_insert_of_mem hv⟩)
    (fun w hw => mem_insert.mpr (h.closed v hv w hw).symm)
  simpa only [← SimpleGraph.ncard_neighborSet] using he

theorem rank_add (h : CutSide G u U) (hc : G.Connected) :
    inducedRank G (insert u U) + inducedRank G (univ \ U) =
      G.edgeFinset.card + 1 - Fintype.card V := by
  have hb := card_le_induce_edges_add_one G (h.connected_insert hc)
  have hh := card_le_induce_edges_add_one G (h.connected_exterior hc)
  have he := h.edge_card_add
  have hn := h.card_insert_add_exterior
  unfold inducedRank
  omega

theorem rank_insert_pos (h : CutSide G u U) (hm : MinimalCounterexample G) (hne : U.Nonempty) :
    0 < inducedRank G (insert u U) := by
  let S := insert u U
  let B := G.induce (S : Set V)
  let r : (S : Set V) := ⟨u, mem_insert_self _ _⟩
  have hcard : Fintype.card (S : Set V) = U.card + 1 :=
    (Fintype.card_coe _).trans (card_insert_of_notMem h.notMem)
  have : Nontrivial (S : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := card_pos.mpr hne
    omega)
  have hlow (x : (S : Set V)) : 2 ≤ B.degree x + if x = r then 1 else 0 := by
    by_cases hx : x = r
    · subst x
      rw [ite_eq_left rfl]
      have hp : 0 < B.degree r :=
        (h.connected_insert hm.connected).preconnected.degree_pos_of_nontrivial r
      omega
    · have hu : x.val ≠ u := fun e => hx (Subtype.ext e)
      have hv : x.val ∈ U := (mem_insert.mp x.property).resolve_left hu
      have he : B.degree x = G.degree x.val := h.degree_insert_eq hv
      rw [he, ite_eq_right hx, add_zero]
      exact hm.two_le_degree _
  have hs := sum_le_sum (s := univ) fun x _ => hlow x
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, B.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_ite_eq', mem_univ, ite_true] at hs
  change 0 < B.edgeFinset.card + 1 - S.card
  have : Fintype.card (S : Set V) = S.card := Fintype.card_coe _
  omega

theorem rank_exterior_pos (h : CutSide G u U) (hm : MinimalCounterexample G)
    (hne : (univ \ insert u U).Nonempty) : 0 < inducedRank G (univ \ U) := by
  rw [← h.insert_opposite]
  exact h.opposite.rank_insert_pos hm hne

end CutSide

end PositiveSquareEnergy
