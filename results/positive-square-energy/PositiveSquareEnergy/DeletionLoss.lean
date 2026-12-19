module

public import PositiveSquareEnergy.CycleBounds
public import PositiveSquareEnergy.GlobalDeletion
public import PositiveSquareEnergy.Minimal

@[expose] public section

/-!
# Total loss under vertex deletion

The scalar comparison gives `eq:loss` for any valid error family. The four
cases of the manuscript use the rank-one bounds and connectedness of every
deletion. The existence of a deletion of rank at most one needs only the
connectedness hypothesis in addition to minimality.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

/-- For fixed positive D, the rational function in the global bound is increasing. -/
theorem mul_div_add_mono {D f X : ℝ} (hD : 0 < D) (hf : 0 ≤ f) (hX : f ≤ X) :
    D * f / (D + f) ≤ D * X / (D + X) := by
  rw [div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg hD (hf.trans hX))]
  linarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hX)]

/-- The scalar rearrangement in `eq:loss`, with X = n+c. -/
theorem loss_of_deletion_sum_bounds {n c D X s Λ : ℝ} (hX : X = n + c) (hp : 0 < D + X)
    (hl : n * (n - 1 + c) - Λ ≤ s) (hu : s ≤ (n - 1) * (D * X / (D + X))) :
    c + (n - 1) * X ^ 2 / (D + X) ≤ Λ := by
  have he : n * (n - 1 + c) - (n - 1) * (D * X / (D + X)) =
      c + (n - 1) * X ^ 2 / (D + X) := by
    subst X
    field_simp
    ring
  rw [← he]
  linarith

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Each graph obtained by deleting a single vertex is connected. -/
def DeletionsConnected : Prop :=
  ∀ v : V, (G.induce (↑(univ.erase v) : Set V)).Connected

/-- Sum arbitrary pointwise lower bounds with error family ε. -/
theorem sum_deletions_lower (ε : V → ℝ)
    (hl : ∀ v, (Fintype.card V : ℝ) - 1 + 1 / 16 - ε v ≤
      attachmentInf (G.induce (↑(univ.erase v) : Set V))) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1 + 1 / 16) - (∑ v, ε v) ≤
      ∑ v : V, attachmentInf (G.induce (↑(univ.erase v) : Set V)) := by
  have hs := sum_le_sum (s := univ) fun v _ => hl v
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] using hs

variable [DecidableRel G.Adj]

/-- The integer m′+1−n′, the cycle rank when the deletion is connected. -/
def deletionRank (v : V) : ℕ :=
  (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card + 1 -
    Fintype.card (↑(univ.erase v) : Set V)

/-- The four values of εᵥ in §4, using a simple cycle for the long odd case. -/
noncomputable def deletionError (v : V) : ℝ := by
  classical
  exact if deletionRank G v = 0 then 1 + 1 / 16
    else if deletionRank G v = 1 then
      if HasLongOddCycle (G.induce (↑(univ.erase v) : Set V)) then 1 / 16 + pentagonDeficit
      else 1 / 16
    else 0

/-- Equation `eq:rank` for a graph whose vertex deletions are connected. -/
theorem deletionRank_add_degree (hc : G.Connected) (hd : DeletionsConnected G) (v : V) :
    deletionRank G v + G.degree v = (G.edgeFinset.card + 1 - Fintype.card V) + 1 := by
  exact rank_erase_add_degree G hc v (hd v)

/-- Rank zero characterizes tree deletions under connectedness. -/
theorem deletionRank_eq_zero_iff_isTree (v : V)
    (hc : (G.induce (↑(univ.erase v) : Set V)).Connected) :
    deletionRank G v = 0 ↔ (G.induce (↑(univ.erase v) : Set V)).IsTree := by
  have he := hc.card_vert_le_card_edgeSet_add_one
  rw [deletionRank, isTree_iff_connected_and_card, and_iff_right hc]
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card] at he ⊢
  omega

/-- Rank one in the count means the deletion has as many edges as vertices. -/
theorem deletionRank_eq_one_iff (v : V) :
    deletionRank G v = 1 ↔ (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card =
      Fintype.card (↑(univ.erase v) : Set V) := by
  unfold deletionRank
  omega

/-- Every low-rank deletion removes a vertex of degree at least the original rank. -/
theorem degree_ge_rank_of_deletionRank_le_one (hc : G.Connected) (hd : DeletionsConnected G)
    (v : V) (hv : deletionRank G v ≤ 1) :
    G.edgeFinset.card + 1 - Fintype.card V ≤ G.degree v := by
  have he := deletionRank_add_degree G hc hd v
  omega

namespace MinimalCounterexample

variable {G}

private theorem deletionD_pos (h : MinimalCounterexample G) :
    0 < 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) := by
  have hn : 4 ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.four_le_card
  have hm : (Fintype.card V : ℝ) + 1 ≤ G.edgeFinset.card := by exact_mod_cast h.manyEdges
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

/-- Use the global inequality at the minimal upper bound X = n+1/16. -/
theorem sum_deletions_upper (h : MinimalCounterexample G) :
    let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
    let X := (Fintype.card V : ℝ) + 1 / 16
    (∑ v : V, attachmentInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) * (D * X / (D + X)) := by
  intro D X
  have hn := h.four_le_card
  have hm := h.manyEdges
  apply (attachmentInf_sum_deletions G (by omega) (by omega)).trans
  have hn' : 4 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left
    (mul_div_add_mono h.deletionD_pos (attachmentInf_nonneg G) h.upper) (by linarith)

/-- The loss estimate for any family satisfying the individual deletion bounds. -/
theorem loss_of_bounds (h : MinimalCounterexample G) (ε : V → ℝ)
    (hl : ∀ v, (Fintype.card V : ℝ) - 1 + 1 / 16 - ε v ≤
      attachmentInf (G.induce (↑(univ.erase v) : Set V))) :
    let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
    let X := (Fintype.card V : ℝ) + 1 / 16
    1 / 16 + ((Fintype.card V : ℝ) - 1) * X ^ 2 / (D + X) ≤ ∑ v, ε v := by
  intro D X
  have hlo := sum_deletions_lower G ε hl
  have hhi := h.sum_deletions_upper
  have hp : 0 < D + X := add_pos h.deletionD_pos (by unfold X; positivity)
  exact loss_of_deletion_sum_bounds rfl hp hlo hhi

/-- The pointwise error bound for one connected deletion, assuming the rank-one estimates. -/
theorem deletion_lower (h : MinimalCounterexample G) (hu : UnicyclicBounds.{u}) (v : V)
    (hc : (G.induce (↑(univ.erase v) : Set V)).Connected) :
    (Fintype.card V : ℝ) - 1 + 1 / 16 - deletionError G v ≤
      attachmentInf (G.induce (↑(univ.erase v) : Set V)) := by
  have hn : (Fintype.card (↑(univ.erase v) : Set V) : ℝ) + 1 = Fintype.card V := by
    exact_mod_cast card_vertices_erase_add_one v
  unfold deletionError
  split
  · rename_i hzero
    have ht := (deletionRank_eq_zero_iff_isTree G v hc).mp hzero
    rw [attachmentInf_of_isTree ht]
    linarith
  · rename_i hzero
    split
    · rename_i hone
      have hm := (deletionRank_eq_one_iff G v).mp hone
      split
      · linarith [(hu _ _ hc hm).1]
      · rename_i hno
        linarith [hu.of_not_hasLongOddCycle _ hc hm hno]
    · rename_i hone
      unfold deletionRank at hzero hone
      rw [sub_zero]
      exact (h.deletion_gt v hc (by omega)).le

/-- Equation `eq:loss` with the specified errors and the two upstream hypotheses. -/
theorem deletion_loss (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hu : UnicyclicBounds.{u}) :
    let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
    let X := (Fintype.card V : ℝ) + 1 / 16
    1 / 16 + ((Fintype.card V : ℝ) - 1) * X ^ 2 / (D + X) ≤ ∑ v, deletionError G v := by
  exact h.loss_of_bounds (deletionError G) fun v => h.deletion_lower hu v (hd v)

/-- If all deletions had rank at least two, zero errors would contradict the loss estimate. -/
theorem exists_tree_or_unicyclic_deletion (h : MinimalCounterexample G)
    (hd : DeletionsConnected G) :
    ∃ v : V, (G.induce (↑(univ.erase v) : Set V)).IsTree ∨
      ((G.induce (↑(univ.erase v) : Set V)).Connected ∧
        (G.induce (↑(univ.erase v) : Set V)).edgeFinset.card =
          Fintype.card (↑(univ.erase v) : Set V)) := by
  by_contra hno
  have hzero (v : V) : (Fintype.card V : ℝ) - 1 + 1 / 16 - 0 ≤
      attachmentInf (G.induce (↑(univ.erase v) : Set V)) := by
    have hne : deletionRank G v ≠ 0 := fun hv =>
      hno ⟨v, Or.inl ((deletionRank_eq_zero_iff_isTree G v (hd v)).mp hv)⟩
    have hne' : deletionRank G v ≠ 1 := fun hv =>
      hno ⟨v, Or.inr ⟨hd v, (deletionRank_eq_one_iff G v).mp hv⟩⟩
    unfold deletionRank at hne hne'
    rw [sub_zero]
    exact (h.deletion_gt v (hd v) (by omega)).le
  have hl := h.loss_of_bounds (fun _ => 0) hzero
  simp only [sum_const_zero] at hl
  have hn : 4 ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.four_le_card
  have h₁ : 0 ≤ (Fintype.card V : ℝ) - 1 := by linarith
  have hD := h.deletionD_pos
  exact hl.not_gt (add_pos_of_pos_of_nonneg (by norm_num)
    (div_nonneg (mul_nonneg h₁ (sq_nonneg _)) (add_pos hD (by positivity)).le))

/-- Some vertex has degree at least the original cycle rank. -/
theorem exists_degree_ge_rank (h : MinimalCounterexample G) (hd : DeletionsConnected G) :
    ∃ v : V, G.edgeFinset.card + 1 - Fintype.card V ≤ G.degree v := by
  obtain ⟨v, hv⟩ := h.exists_tree_or_unicyclic_deletion hd
  refine ⟨v, degree_ge_rank_of_deletionRank_le_one G h.connected hd v ?_⟩
  rcases hv with ht | ⟨_, hm⟩
  · exact ((deletionRank_eq_zero_iff_isTree G v (hd v)).mpr ht).trans_le (by decide)
  · exact ((deletionRank_eq_one_iff G v).mpr hm).le

end MinimalCounterexample

end PositiveSquareEnergy
