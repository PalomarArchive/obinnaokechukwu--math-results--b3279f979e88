module

public import PositiveSquareEnergy.DeletionLoss
public import PositiveSquareEnergy.CutCounts

@[expose] public section

/-!
# Choosing a side of small rank

For `lem:nocut`, first minimize the order of a nonempty proper interior
with the required rank bound. The minimizing interior must be connected,
and deleting any of its vertices leaves the whole graph connected.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A side meeting the rank and connectivity conditions of `lem:nocut`. -/
structure SmallCutSide (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (U : Finset V) : Prop
    extends CutSide G u U where
  nonempty : U.Nonempty
  opposite_nonempty : (univ \ insert u U).Nonempty
  small : 2 * inducedRank G (insert u U) ≤ G.edgeFinset.card + 1 - Fintype.card V
  connected : (G.induce (U : Set V)).Connected
  deletions : ∀ v ∈ U, (G.induce (↑(univ.erase v) : Set V)).Connected

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {U : Finset V}

theorem SmallCutSide.card_exterior_lt (h : SmallCutSide G u U) :
    (univ \ U).card < Fintype.card V := by
  have hn := card_exterior_add_card U
  have hp := card_pos.mpr h.nonempty
  omega

theorem MinimalCounterexample.exists_smallCutSide (h : MinimalCounterexample G)
    (hd : ¬ DeletionsConnected G) : ∃ u U, SmallCutSide G u U := by
  classical
  let good (m : ℕ) := ∃ (u : V) (U : Finset V), CutSide G u U ∧ U.Nonempty ∧
    (univ \ insert u U).Nonempty ∧
    2 * inducedRank G (insert u U) ≤ G.edgeFinset.card + 1 - Fintype.card V ∧ U.card = m
  have hex : ∃ m, good m := by
    obtain ⟨u, hu⟩ := not_forall.mp hd
    obtain ⟨U, hs, hne, ho⟩ := exists_cutSide_of_not_connected_erase G u
      (by have := h.four_le_card; omega) hu
    have hr := hs.rank_add h.connected
    by_cases hl : 2 * inducedRank G (insert u U) ≤ G.edgeFinset.card + 1 - Fintype.card V
    · exact ⟨U.card, u, U, hs, hne, ho, hl, rfl⟩
    · refine ⟨_, u, univ \ insert u U, hs.opposite, ho, ?_, ?_, rfl⟩
      · rw [hs.insert_opposite]
        simpa using hne
      · rw [hs.insert_opposite]
        omega
  obtain ⟨u, U, hs, hne, ho, hr, hcard⟩ := Nat.find_spec hex
  have lower {v : V} {W : Finset V} (hw : CutSide G v W) (hn : W.Nonempty)
      (hsub : insert v W ⊆ insert u U) : U.card ≤ W.card := by
    have he : (univ \ insert v W).Nonempty := by
      obtain ⟨x, hx⟩ := ho
      exact ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hx' => (mem_sdiff.mp hx).2 (hsub hx')⟩⟩
    have hm := inducedRank_mono G (insert_nonempty v W) hsub (hs.connected_insert h.connected)
    rw [hcard]
    exact Nat.find_min' hex ⟨v, W, hw, hn, he, by omega, rfl⟩
  refine ⟨u, U, hs, hne, ho, hr, ?_, ?_⟩
  · by_contra hc
    obtain ⟨W, hw, hn, hsub⟩ := hs.exists_smaller_of_not_connected hne hc
    exact (card_lt_card hsub).not_ge (lower hw hn
      (insert_subset_iff.mpr ⟨mem_insert_self _ _, hsub.1.trans (subset_insert _ _)⟩))
  · intro v hv
    by_contra hc
    obtain ⟨W, hw, hn, hsub⟩ := hs.exists_nested_of_not_connected_erase h.connected hv hc
    have hl := lower hw hn (insert_subset_iff.mpr ⟨mem_insert_of_mem hv,
      hsub.trans ((erase_subset v U).trans (subset_insert _ _))⟩)
    have he := card_le_card hsub
    rw [card_erase_of_mem hv] at he
    have hp := card_pos.mpr hne
    omega

end PositiveSquareEnergy
