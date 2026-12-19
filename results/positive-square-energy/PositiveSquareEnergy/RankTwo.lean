module

public import PositiveSquareEnergy.OddCycleSupport
public import PositiveSquareEnergy.RankTwoLoss

@[expose] public section

/-!
# Excluding cycle rank two

The long odd support count and the degree table give both bounds on the
number of exceptional deletions. The strong-gap implication explicitly
records the remaining unicyclic, no-cut and diamond inputs.
-/

namespace PositiveSquareEnergy

universe u

/-- A simple graph on four vertices with five edges is a diamond. -/
def DiamondBound : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 4 → G.edgeFinset.card = 5 → 5 ≤ attachmentInf G

namespace MinimalCounterexample

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The rank-two loss contradiction for all orders at least five. -/
theorem not_rank_two_of_five_le (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hu : UnicyclicBounds.{u}) (hk : G.edgeFinset.card + 1 - Fintype.card V = 2)
    (hn : 5 ≤ Fintype.card V) : False := by
  obtain ⟨v, _, _, hv, _, _⟩ := h.rank_two_vertices hd hk
  have ht : (G.induce (↑(Finset.univ.erase v) : Set V)).IsTree := by
    apply (deletionRank_eq_zero_iff_isTree G v (hd v)).mp
    have hc := h.rank_two_degree_cases hd hk v
    omega
  have ha := h.card_longOddDeletions_le hd hk
  have hb := card_longOddDeletions_le_twice v hv ht
  have hl := h.deletion_loss hd hu
  have he := h.rank_two_deletion_error_sum hd hk
  refine rank_two_loss_incompatible (n := Fintype.card V) (t := (longOddDeletions G).card)
    ?_ ?_ ?_ he.le ?_
  · exact_mod_cast hn
  · rw [le_sub_iff_add_le]
    exact_mod_cast ha
  · have hb' : ((longOddDeletions G).card : ℝ) ≤ 2 * (↑(Fintype.card V - 5) : ℝ) := by
      exact_mod_cast hb
    rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hb'
  · have hm : G.edgeFinset.card = Fintype.card V + 1 := by omega
    rwa [hm, Nat.cast_add, Nat.cast_one] at hl

/-- Lemma `lem:two` under the unicyclic, no-cut and diamond assumptions. -/
theorem not_rank_two (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hu : UnicyclicBounds.{u}) (hb : DiamondBound.{u})
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) : False := by
  by_cases hn : 5 ≤ Fintype.card V
  · exact h.not_rank_two_of_five_le hd hu hk hn
  have hn' : Fintype.card V = 4 := by have := h.four_le_card; omega
  have hm : G.edgeFinset.card = 5 := by omega
  have hl := hb V G hn' hm
  have he := h.upper
  rw [hn'] at he
  norm_num at he
  linarith

end MinimalCounterexample

/-- The rank exclusions reduce `eq:strong` to three explicit inputs. -/
theorem strongGap_of_unicyclicBounds_of_noCut_of_diamondBound (hu : UnicyclicBounds.{u})
    (hd : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      MinimalCounterexample G → DeletionsConnected G)
    (hb : DiamondBound.{u}) : StrongGap.{u} := by
  apply strongGap_of_no_minimalCounterexample
  intro V fv dv G da h
  have hd' := hd V G h
  exact h.not_rank_two hd' hu hb (h.rank_eq_two hd' hu)

end PositiveSquareEnergy
