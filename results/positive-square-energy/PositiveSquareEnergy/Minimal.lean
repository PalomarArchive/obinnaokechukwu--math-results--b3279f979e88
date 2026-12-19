module

public import PositiveSquareEnergy.Leaf
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

/-!
# Minimal counterexamples to the attachment gap

The reduction in §4 minimizes the graph order over all connected counterexamples
in one universe. No choice of a realization attaining the infimum is needed.
The deletion identities use the same induced graph as the leaf and trial estimates.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

/-- The least-order graph witnessing failure of `eq:strong`. -/
structure MinimalCounterexample {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  connected : G.Connected
  manyEdges : Fintype.card V + 1 ≤ G.edgeFinset.card
  upper : attachmentInf G ≤ (Fintype.card V : ℝ) + 1 / 16
  smaller : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < Fintype.card V → H.Connected → Fintype.card W + 1 ≤ H.edgeFinset.card →
      attachmentInf H > (Fintype.card W : ℝ) + 1 / 16

/-- Select a least failing order, retaining the original graph and all its instances. -/
theorem exists_minimalCounterexample (h : ¬ StrongGap.{u}) :
    ∃ (V : Type u) (fv : Fintype V) (dv : DecidableEq V) (G : SimpleGraph V)
      (da : DecidableRel G.Adj), @MinimalCounterexample V fv dv G da := by
  classical
  let fails (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
    G.Connected ∧ Fintype.card V + 1 ≤ G.edgeFinset.card ∧
      attachmentInf G ≤ (Fintype.card V : ℝ) + 1 / 16
  let bad (n : ℕ) := ∃ (V : Type u) (fv : Fintype V) (dv : DecidableEq V)
    (G : SimpleGraph V) (da : DecidableRel G.Adj),
      @Fintype.card V fv = n ∧ @fails V fv dv G da
  have hp : ∃ n, bad n := by
    by_contra hn
    apply h
    intro V fv dv G da hc hm
    by_contra! hu
    exact hn ⟨Fintype.card V, V, fv, dv, G, da, rfl, hc, hm, hu⟩
  obtain ⟨V, fv, dv, G, da, hn, hc, hm, hu⟩ := Nat.find_spec hp
  refine ⟨V, fv, dv, G, da, hc, hm, hu, ?_⟩
  intro W fw dw H db hlt hconn he
  by_contra! hfail
  have hw : bad (Fintype.card W) := ⟨W, fw, dw, H, db, rfl, hconn, he, hfail⟩
  exact (Nat.find_min' hp hw).not_gt (hlt.trans_eq hn)

/-- It suffices to derive a contradiction from an arbitrary minimal counterexample. -/
theorem strongGap_of_no_minimalCounterexample
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ MinimalCounterexample G) : StrongGap.{u} := by
  by_contra hf
  obtain ⟨V, fv, dv, G, da, hg⟩ := exists_minimalCounterexample hf
  exact @h V fv dv G da hg

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Deleting a vertex removes exactly one vertex. -/
theorem card_vertices_erase_add_one (v : V) :
    Fintype.card (↑(univ.erase v) : Set V) + 1 = Fintype.card V := by
  have he : Fintype.card (↑(univ.erase v) : Set V) = (univ.erase v).card := Fintype.card_coe _
  rw [he, card_erase_of_mem (mem_univ v), card_univ]
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  omega

private theorem erase_set_eq_compl_singleton (v : V) :
    (↑(univ.erase v) : Set V) = {v}ᶜ := by
  ext x
  simp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deleting a vertex removes exactly its incident edges. -/
theorem card_edges_erase_add_degree (v : V) :
    (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have he : (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card =
      (G.induce {v}ᶜ).edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      erase_set_eq_compl_singleton]
  rw [he, G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)

/-- Erasing a leaf preserves connectedness. -/
theorem connected_erase_of_degree_eq_one (hc : G.Connected) (v : V) (hv : G.degree v = 1) :
    (G.induce (↑(univ.erase v) : Set V)).Connected := by
  rw [erase_set_eq_compl_singleton]
  exact hc.induce_compl_singleton_of_degree_eq_one hv

/-- The additive form of `eq:rank` whenever G and its deletion are connected. -/
theorem rank_erase_add_degree (hc : G.Connected) (v : V)
    (hd : (G.induce (↑(univ.erase v) : Set V)).Connected) :
    ((G.induce (↑(univ.erase v) : Set V)).edgeFinset.card + 1 -
        Fintype.card (↑(univ.erase v) : Set V)) + G.degree v =
      (G.edgeFinset.card + 1 - Fintype.card V) + 1 := by
  have h₁ := hc.card_vert_le_card_edgeSet_add_one
  have h₂ := hd.card_vert_le_card_edgeSet_add_one
  have hv := card_vertices_erase_add_one v
  have he := card_edges_erase_add_degree G v
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card] at h₁ h₂
  omega

namespace MinimalCounterexample

variable {G}

/-- Any minimal counterexample witnesses failure of the strong gap. -/
theorem not_strongGap (h : MinimalCounterexample G) : ¬ StrongGap.{u} := by
  intro gap
  exact (gap V G h.connected h.manyEdges).not_ge h.upper

/-- At orders below four the edge threshold exceeds the number of possible edges. -/
theorem four_le_card (h : MinimalCounterexample G) : 4 ≤ Fintype.card V := by
  have hmax := h.manyEdges.trans (card_edgeFinset_le_card_choose_two (G := G))
  generalize Fintype.card V = n at hmax ⊢
  by_contra! hn
  interval_cases n <;> norm_num [Nat.choose] at hmax

/-- A connected deletion of rank at least two satisfies the strict smaller-order bound. -/
theorem deletion_gt (h : MinimalCounterexample G) (v : V)
    (hc : (G.induce (↑(univ.erase v) : Set V)).Connected)
    (hm : Fintype.card (↑(univ.erase v) : Set V) + 1 ≤
      (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card) :
    attachmentInf (G.induce (↑(univ.erase v) : Set V)) >
      (Fintype.card V : ℝ) - 1 + 1 / 16 := by
  have hv := card_vertices_erase_add_one v
  have hlt : Fintype.card (↑(univ.erase v) : Set V) < Fintype.card V := by omega
  have hl := h.smaller _ _ hlt hc hm
  have hr : (Fintype.card (↑(univ.erase v) : Set V) : ℝ) + 1 = Fintype.card V := by
    exact_mod_cast hv
  linarith

/-- The strict deletion loss `eq:strict` at every vertex meeting the two deletion hypotheses. -/
theorem strict_deletion (h : MinimalCounterexample G) (v : V)
    (hc : (G.induce (↑(univ.erase v) : Set V)).Connected)
    (hm : Fintype.card (↑(univ.erase v) : Set V) + 1 ≤
      (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card) :
    attachmentInf G - attachmentInf (G.induce (↑(univ.erase v) : Set V)) < 1 := by
  linarith [h.upper, h.deletion_gt v hc hm]

/-- Connectedness excludes degree zero, and the leaf inequality rules out degree one. -/
theorem two_le_degree (h : MinimalCounterexample G) (v : V) : 2 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.four_le_card; omega)
  have hp := h.connected.preconnected.degree_pos_of_nontrivial v
  by_contra! hlt
  have hv : G.degree v = 1 := by omega
  have hc := connected_erase_of_degree_eq_one G h.connected v hv
  have he := card_edges_erase_add_degree G v
  have hn := card_vertices_erase_add_one v
  have hm := h.manyEdges
  have hs := h.strict_deletion v hc (by omega)
  linarith [attachmentInf_leaf (G := G) v hv]

end MinimalCounterexample

end PositiveSquareEnergy
