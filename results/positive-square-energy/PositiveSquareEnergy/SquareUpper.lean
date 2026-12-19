module

public import PositiveSquareEnergy.RandicRayleigh
public import PositiveSquareEnergy.Phase
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # A sharp upper bound from the zero trace

Removing one positive eigenvalue leaves the negative moments unchanged.
Equality in the resulting Cauchy–Schwarz estimate determines the entire
negative spectrum, including multiplicities.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix

private theorem constant_of_sq_sum_eq {V : Type*} (s : Finset V) (f : V → ℝ)
    (hp : 0 < ∑ i ∈ s, f i)
    (he : (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2) :
    ∃ β : ℝ, 0 < β ∧ ∀ i ∈ s, f i = β := by
  have hs : 0 < (s.card : ℝ) := by
    rw [Nat.cast_pos, card_pos]
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hp
    exact hp.false
  let β := (∑ i ∈ s, f i) / s.card
  have hb : (s.card : ℝ) * β = ∑ i ∈ s, f i := mul_div_cancel₀ _ hs.ne'
  have hz : ∑ i ∈ s, (f i - β) ^ 2 = 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      nsmul_eq_mul]
    apply (mul_right_inj' hs.ne').mp
    rw [← hb] at he ⊢
    linarith only [he]
  refine ⟨β, div_pos hp hs, fun i hi => ?_⟩
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_adjEigenvalues_eq_zero :
    ∑ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i = 0 := by
  exact sum_eigenvalues_eq_zero _ (G.isHermitian_adjMatrix ℂ) (by simp [Matrix.trace])

theorem sum_adjEigenvalues_posPart_eq_negPart :
    ∑ i, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁺ =
      ∑ i, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻ := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simpa only [posPart_sub_negPart] using sum_adjEigenvalues_eq_zero G

theorem graphPositiveEnergy_le_sq_sum_posPart :
    graphPositiveEnergy G ≤ (∑ i, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁺) ^ 2 := by
  refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg fun _ _ => posPart_nonneg _)
  apply le_of_eq
  unfold graphPositiveEnergy positiveEnergy
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [posPart_eq_self.mpr h.le]
  · rename_i h
    rw [posPart_eq_zero.mpr (le_of_not_gt h)]
    norm_num

theorem exists_pos_adjEigenvalue (hm : 0 < G.edgeFinset.card) :
    ∃ i, 0 < (G.isHermitian_adjMatrix ℂ).eigenvalues i := by
  obtain ⟨⟨u, v⟩, _⟩ := card_pos.mp hm
  have : Nonempty V := ⟨u⟩
  obtain ⟨i, hi⟩ := exists_adjEigenvalue_eq_largest G
  exact ⟨i, hi.symm ▸ largestAdjEigenvalue_pos G hm⟩

private theorem erased_negative_moments (j : V)
    (hj : 0 < (G.isHermitian_adjMatrix ℂ).eigenvalues j) :
    ((univ.erase j).card : ℝ) = (Fintype.card V : ℝ) - 1 ∧
    (∑ i ∈ univ.erase j, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻) =
      ∑ i, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻ ∧
    (∑ i ∈ univ.erase j, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻ ^ 2) =
      graphNegativeEnergy G := by
  have hz := negPart_eq_zero.mpr hj.le
  refine ⟨?_, ?_, ?_⟩
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hn, Nat.cast_one]
  · rw [sum_erase_eq_sub (mem_univ _), hz, sub_zero]
  · rw [sum_erase_eq_sub (mem_univ _), hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
    unfold graphNegativeEnergy negativeEnergy
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h
      rw [negPart_eq_neg.mpr h.le, neg_sq]
    · rename_i h
      rw [negPart_eq_zero.mpr (le_of_not_gt h)]
      norm_num

theorem sq_sum_negPart_le_card_mul_graphNegativeEnergy (hm : 0 < G.edgeFinset.card) :
    (∑ i, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * graphNegativeEnergy G := by
  obtain ⟨j, hj⟩ := exists_pos_adjEigenvalue G hm
  obtain ⟨hc, h₁, h₂⟩ := erased_negative_moments G j hj
  rw [← hc, ← h₁, ← h₂]
  exact sq_sum_le_card_mul_sum_sq

theorem graphPositiveEnergy_le_card_sub_one_mul_negative (hm : 0 < G.edgeFinset.card) :
    graphPositiveEnergy G ≤ ((Fintype.card V : ℝ) - 1) * graphNegativeEnergy G := by
  have h := graphPositiveEnergy_le_sq_sum_posPart G
  rw [sum_adjEigenvalues_posPart_eq_negPart] at h
  exact h.trans (sq_sum_negPart_le_card_mul_graphNegativeEnergy G hm)

theorem card_mul_graphPositiveEnergy_le (hm : 0 < G.edgeFinset.card) :
    (Fintype.card V : ℝ) * graphPositiveEnergy G ≤
      2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rw [← graph_energy_sum G]
  linarith only [graphPositiveEnergy_le_card_sub_one_mul_negative G hm]

theorem adjEigenvalues_of_card_mul_graphPositiveEnergy_eq (hm : 0 < G.edgeFinset.card)
    (heq : (Fintype.card V : ℝ) * graphPositiveEnergy G =
      2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1)) :
    ∃ j : V, ∃ β : ℝ, 0 < β ∧ 0 < (G.isHermitian_adjMatrix ℂ).eigenvalues j ∧
      ∀ i, i ≠ j → (G.isHermitian_adjMatrix ℂ).eigenvalues i = -β := by
  obtain ⟨j, hj⟩ := exists_pos_adjEigenvalue G hm
  obtain ⟨hc, h₁, h₂⟩ := erased_negative_moments G j hj
  have hp : 0 < ∑ i ∈ univ.erase j, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻ := by
    rw [h₁, ← sum_adjEigenvalues_posPart_eq_negPart]
    exact (posPart_pos hj).trans_le (single_le_sum
      (f := fun i => ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁺)
      (fun _ _ => posPart_nonneg _) (mem_univ j))
  have he : (∑ i ∈ univ.erase j, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻) ^ 2 =
      ((univ.erase j).card : ℝ) *
        ∑ i ∈ univ.erase j, ((G.isHermitian_adjMatrix ℂ).eigenvalues i)⁻ ^ 2 := by
    rw [hc, h₁, h₂]
    refine le_antisymm (sq_sum_negPart_le_card_mul_graphNegativeEnergy G hm) ?_
    rw [← graph_energy_sum G] at heq
    rw [← sum_adjEigenvalues_posPart_eq_negPart]
    linarith only [heq, graphPositiveEnergy_le_sq_sum_posPart G]
  obtain ⟨β, hb, hβ⟩ := constant_of_sq_sum_eq _ _ hp he
  refine ⟨j, β, hb, hj, fun i hi => ?_⟩
  have h := hβ i (mem_erase.mpr ⟨hi, mem_univ _⟩)
  have hn := negPart_pos_iff.mp (h.symm ▸ hb)
  rw [negPart_eq_neg.mpr hn.le] at h
  linarith only [h]

end PositiveSquareEnergy
