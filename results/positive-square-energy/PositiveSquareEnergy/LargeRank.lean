module

public import PositiveSquareEnergy.DeletionLoss

@[expose] public section

/-!
# Excluding large cycle rank

In a minimal counterexample with connected vertex deletions, the sum of the
degree excesses controls the two degrees that can contribute to the deletion
error. Under the rank-one estimates, comparing this with the total loss leaves
only cycle rank two.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

/-- Strict comparison used to replace X by n in the loss estimate. -/
theorem loss_fraction_strict_mono {D n X : ℝ} (hD : 0 < D) (hn : 0 < n) (hx : n < X) :
    n ^ 2 / (D + n) < X ^ 2 / (D + X) := by
  have hX := hn.trans hx
  have hsub := sub_pos.mpr hx
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < (X - n) * (D * (X + n) + X * n) by positivity]

private theorem loss_fraction_gt_of_denominator {n D b : ℝ} (hn : 1 < n)
    (hD : 0 < D) (hb : 0 < b) (hden : D + n ≤ (n - 1) * b) :
    n ^ 2 / b < (n - 1) * (n + 1 / 16) ^ 2 / (D + (n + 1 / 16)) := by
  have hn' : 0 < n := by linarith
  have h := loss_fraction_strict_mono hD hn' (show n < n + 1 / 16 by linarith)
  have hmul := mul_lt_mul_of_pos_left h (sub_pos.mpr hn)
  rw [← mul_div_assoc, ← mul_div_assoc] at hmul
  apply lt_of_le_of_lt _ hmul
  rw [div_le_div_iff₀ hb (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg n)]

/-- The lower comparison when no degree is k+1. -/
theorem large_rank_loss_lower {n m : ℝ} (hn : 4 ≤ n) (hm : 0 < m) (hu : m ≤ 2 * n - 2) :
    let D := 2 * m * (n - 2)
    let X := n + 1 / 16
    3 / 2 < 1 / 16 + (n - 1) * X ^ 2 / (D + X) := by
  intro D X
  have hn' : 0 < n - 2 := by linarith
  have hb : 0 < 4 * n - 6 := by linarith
  have hden : D + n ≤ (n - 1) * (4 * n - 6) := by
    unfold D
    linarith only [hn, mul_le_mul_of_nonneg_right hu hn'.le]
  have hmin : 3 / 2 ≤ n ^ 2 / (4 * n - 6) := by
    rw [le_div_iff₀ hb]
    linarith only [sq_nonneg (n - 3)]
  have hD : 0 < D := mul_pos (by positivity) hn'
  have hs := loss_fraction_gt_of_denominator (by linarith) hD hb hden
  unfold X
  linarith only [hmin, hs]

/-- The stronger lower comparison when a degree is k+1. -/
theorem large_rank_loss_lower_of_tree {n m : ℝ} (hn : 5 ≤ n) (hm : 0 < m)
    (hu : m ≤ 2 * n - 3) :
    let D := 2 * m * (n - 2)
    let X := n + 1 / 16
    1 / 16 + 25 / 12 < 1 / 16 + (n - 1) * X ^ 2 / (D + X) := by
  intro D X
  have hn' : 0 < n - 2 := by linarith
  have hb : 0 < 4 * n - 8 := by linarith
  have hden : D + n ≤ (n - 1) * (4 * n - 8) := by
    unfold D
    linarith only [hn, mul_le_mul_of_nonneg_right hu hn'.le]
  have hmin : 25 / 12 ≤ n ^ 2 / (4 * n - 8) := by
    rw [le_div_iff₀ hb]
    linarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 3 * n - 10 by linarith)]
  have hD : 0 < D := mul_pos (by positivity) hn'
  exact add_lt_add_right (hmin.trans_lt
    (loss_fraction_gt_of_denominator (by linarith) hD hb hden)) _

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of vertices of degree j. -/
def degreeCount (j : ℕ) : ℕ :=
  (univ.filter fun v => G.degree v = j).card

theorem degreeCount_pos_iff (j : ℕ) :
    0 < degreeCount G j ↔ ∃ v : V, G.degree v = j := by
  simp [degreeCount, card_pos, Finset.Nonempty]

namespace MinimalCounterexample

variable {G} [DecidableEq V]

/-- The minimum degree allows subtraction of two in the naturals at each vertex. -/
theorem sum_degree_sub_two (h : MinimalCounterexample G) {k : ℕ}
    (hr : G.edgeFinset.card + 1 - Fintype.card V = k) :
    (∑ v, (G.degree v - 2)) = 2 * (k - 1) := by
  have he : ∑ v, (G.degree v - 2 + 2) = ∑ v, G.degree v :=
    sum_congr rfl fun v _ => Nat.sub_add_cancel (h.two_le_degree v)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at he
  have hm := h.manyEdges
  omega

/-- The two relevant degrees contribute at most the full degree excess. -/
theorem degreeCount_weighted_le (h : MinimalCounterexample G) {k : ℕ}
    (hr : G.edgeFinset.card + 1 - Fintype.card V = k) (hk : 3 ≤ k) :
    (k - 1) * degreeCount G (k + 1) + (k - 2) * degreeCount G k ≤ 2 * (k - 1) := by
  have hle (v : V) :
      (if G.degree v = k + 1 then k - 1 else 0) +
        (if G.degree v = k then k - 2 else 0) ≤ G.degree v - 2 := by
    split_ifs <;> omega
  have hs := sum_le_sum (s := univ) fun v _ => hle v
  rw [h.sum_degree_sub_two hr, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs
  simpa only [degreeCount, mul_comm] using hs

/-- Twice the degree k+1 count plus the degree k count is at most four. -/
theorem degreeCount_le_four (h : MinimalCounterexample G) {k : ℕ}
    (hr : G.edgeFinset.card + 1 - Fintype.card V = k) (hk : 3 ≤ k) :
    2 * degreeCount G (k + 1) + degreeCount G k ≤ 4 := by
  have hweight := h.degreeCount_weighted_le hr hk
  have hb := Nat.mul_le_mul_right (degreeCount G k) (show k - 1 ≤ 2 * (k - 2) by omega)
  apply Nat.le_of_mul_le_mul_left (c := k - 1) _ (by omega)
  linarith only [hweight, hb]

/-- Only the two largest possible degrees can receive a positive error. -/
theorem error_sum_le_degreeCount (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    {k : ℕ} (hr : G.edgeFinset.card + 1 - Fintype.card V = k) :
    (∑ v, deletionError G v) ≤ (1 + 1 / 16) * (degreeCount G (k + 1) : ℝ) +
      (1 / 16 + pentagonDeficit) * (degreeCount G k : ℝ) := by
  have hle (v : V) :
      deletionError G v ≤ (if G.degree v = k + 1 then (1 + 1 / 16 : ℝ) else 0) +
        (if G.degree v = k then 1 / 16 + pentagonDeficit else 0) := by
    have he := deletionRank_add_degree G h.connected hd v
    unfold deletionError
    split
    · simp [show G.degree v = k + 1 by omega]
    · split
      · rw [ite_eq_right (show G.degree v ≠ k + 1 by omega), ite_eq_left (show G.degree v = k by omega),
          zero_add]
        split
        · exact le_rfl
        · linarith [one_fifth_lt_pentagonDeficit]
      · rw [ite_eq_right (show G.degree v ≠ k + 1 by omega), ite_eq_right (show G.degree v ≠ k by omega),
          zero_add]
  have hs := sum_le_sum (s := univ) fun v _ => hle v
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hs
  simpa only [degreeCount, mul_comm] using hs

/-- The contradiction in `lem:large`, assuming the no-cut and rank-one estimates. -/
theorem not_large_rank (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hu : UnicyclicBounds.{u}) (hk : 3 ≤ G.edgeFinset.card + 1 - Fintype.card V) :
    False := by
  let k := G.edgeFinset.card + 1 - Fintype.card V
  have hr : G.edgeFinset.card + 1 - Fintype.card V = k := rfl
  have hcounts : 2 * (degreeCount G (k + 1) : ℝ) + degreeCount G k ≤ 4 := by
    exact_mod_cast h.degreeCount_le_four hr hk
  have hδ : 1 / 16 + pentagonDeficit ≤ 3 / 10 := by
    linarith [pentagonDeficit_lt_nineteen_div_eighty]
  have hB : (0 : ℝ) ≤ degreeCount G k := by positivity
  have hupper := (h.error_sum_le_degreeCount hd hr).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ hB))
  have hlower := h.deletion_loss hd hu
  have he := h.manyEdges
  have hm : (0 : ℝ) < G.edgeFinset.card := by
    exact_mod_cast (show 0 < G.edgeFinset.card by omega)
  by_cases ha : degreeCount G (k + 1) = 0
  · obtain ⟨v, hv⟩ := h.exists_degree_ge_rank hd
    have hdv := G.degree_lt_card_verts v
    have hbound : (G.edgeFinset.card : ℝ) + 2 ≤ 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast (show G.edgeFinset.card + 2 ≤ 2 * Fintype.card V by omega)
    have hn : 4 ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.four_le_card
    have hlt := (large_rank_loss_lower hn hm (by linarith)).trans_le hlower
    rw [ha, Nat.cast_zero] at hupper hcounts
    linarith only [hupper, hcounts, hlt]
  · obtain ⟨v, hv⟩ := (degreeCount_pos_iff G _).mp (Nat.pos_of_ne_zero ha)
    have hdv := G.degree_lt_card_verts v
    have hbound : (G.edgeFinset.card : ℝ) + 3 ≤ 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast (show G.edgeFinset.card + 3 ≤ 2 * Fintype.card V by omega)
    have hn : 5 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 5 ≤ Fintype.card V by omega)
    have hlt := (large_rank_loss_lower_of_tree hn hm (by linarith)).trans_le hlower
    linarith only [hupper, hcounts, hB, hlt]

/-- The sole rank remaining after the large-rank exclusion. -/
theorem rank_eq_two (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hu : UnicyclicBounds.{u}) : G.edgeFinset.card + 1 - Fintype.card V = 2 := by
  have hlt : ¬ 3 ≤ G.edgeFinset.card + 1 - Fintype.card V := h.not_large_rank hd hu
  have he := h.manyEdges
  omega

end MinimalCounterexample

end PositiveSquareEnergy
