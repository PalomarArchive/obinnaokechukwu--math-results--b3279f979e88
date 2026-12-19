module

public import PositiveSquareEnergy.TriangleFreeSpectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Spectrum in the triangle-free equality case

The sharp remainder forces both energy signs to equal the edge count.
After removing one largest eigenvalue, the remaining nonnegative
cubic expression forces exactly one nonzero label at its negative.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full equality spectrum, with the two nonzero multiplicities pinned by their labels. -/
theorem two_eigenvalue_labels (d : V → ℝ) {ρ : ℝ} (hp : 0 < ρ)
    (hb : ∀ i, |d i| ≤ ρ) (k : V) (hk : d k = ρ)
    (hsq : ∑ i, d i ^ 2 = 2 * ρ ^ 2) (hcube : ∑ i, d i ^ 3 = 0) :
    ∃ j : V, j ≠ k ∧ d j = -ρ ∧ ∀ i : V, i ≠ k → i ≠ j → d i = 0 := by
  let p (i : V) := d i ^ 2 * (ρ + d i)
  have hsum : ∑ i, p i = 2 * ρ ^ 3 := by
    calc
      _ = (∑ i, d i ^ 2) * ρ + ∑ i, d i ^ 3 := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by dsimp [p]; ring
      _ = _ := by rw [hsq, hcube]; ring
  have hrest : ∑ i ∈ univ.erase k, p i = 0 := by
    rw [sum_erase_eq_sub (mem_univ _), hsum]
    dsimp [p]
    rw [hk]
    ring
  have hn (i : V) (_ : i ∈ univ.erase k) : 0 ≤ p i :=
    mul_nonneg (sq_nonneg _) (by linarith only [(abs_le.mp (hb i)).1])
  have hr : ∑ i ∈ univ.erase k, d i ^ 2 = ρ ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ _), hsq, hk]
    ring
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ univ.erase k, d j ≠ 0 := by
    by_contra! hall
    have hz : ∑ i ∈ univ.erase k, d i ^ 2 = 0 :=
      sum_eq_zero fun i hi => by rw [hall i hi]; norm_num
    exact (sq_pos_of_pos hp).ne' (hr.symm.trans hz)
  have hjneg : d j = -ρ := by
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp hrest j hj
    have := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hne)
    linarith only [this]
  have hz : ∑ i ∈ (univ.erase k).erase j, d i ^ 2 = 0 := by
    rw [sum_erase_eq_sub hj, hr, hjneg, neg_sq, sub_self]
  refine ⟨j, (mem_erase.mp hj).1, hjneg, fun i hik hij => ?_⟩
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i
    (mem_erase.mpr ⟨hij, mem_erase.mpr ⟨hik, mem_univ _⟩⟩))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_adjEigenvalues_sq :
    ∑ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← graph_energy_sum G, graphPositiveEnergy, graphNegativeEnergy, positiveEnergy, negativeEnergy,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy ((G.isHermitian_adjMatrix ℂ).eigenvalues i) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem triangleFree_energy_eq (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card)
    (he : Real.sqrt (graphPositiveEnergy G) = randicIndex G) :
    largestAdjEigenvalue G ^ 2 = (G.edgeFinset.card : ℝ) ∧
    graphPositiveEnergy G = (G.edgeFinset.card : ℝ) ∧
    graphNegativeEnergy G = (G.edgeFinset.card : ℝ) := by
  have hp := largestAdjEigenvalue_pos G hm
  have hn : 0 ≤ graphPositiveEnergy G :=
    sum_nonneg fun _ _ => by split <;> positivity
  obtain ⟨hl, hu⟩ := triangleFree_sqrt_le G hf hm
  have hmid := le_antisymm hl (hu.trans_eq he.symm)
  have hsq := congrArg (fun x : ℝ => x ^ 2) ((eq_div_iff hp.ne').mp hmid)
  rw [mul_pow, Real.sq_sqrt hn, mul_comm] at hsq
  have hρ : largestAdjEigenvalue G ^ 2 = (G.edgeFinset.card : ℝ) := by
    have hb := triangleFree_energy_bound G hf hm
    have hz : ((G.edgeFinset.card : ℝ) - largestAdjEigenvalue G ^ 2) ^ 2 ≤ 0 := by
      linarith only [hsq, hb]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))).symm
  have hpos : graphPositiveEnergy G = (G.edgeFinset.card : ℝ) := by
    rw [hρ, pow_two] at hsq
    exact mul_left_cancel₀ (Nat.cast_pos.mpr hm).ne' hsq
  exact ⟨hρ, hpos, by linarith only [hpos, graph_energy_sum G]⟩

theorem triangleFree_eigenvalues (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card)
    (he : Real.sqrt (graphPositiveEnergy G) = randicIndex G) :
    let d := (G.isHermitian_adjMatrix ℂ).eigenvalues
    ∃ k j : V, j ≠ k ∧ d k = largestAdjEigenvalue G ∧ d j = -largestAdjEigenvalue G ∧
      ∀ i : V, i ≠ k → i ≠ j → d i = 0 := by
  intro d
  obtain ⟨⟨v, _⟩, _⟩ := card_pos.mp hm
  have : Nonempty V := ⟨v⟩
  obtain ⟨k, hk⟩ := exists_adjEigenvalue_eq_largest G
  have hs : ∑ i, d i ^ 2 = 2 * largestAdjEigenvalue G ^ 2 := by
    rw [(triangleFree_energy_eq G hf hm he).1]
    exact sum_adjEigenvalues_sq G
  obtain ⟨j, hj, hj', hz⟩ := two_eigenvalue_labels d (largestAdjEigenvalue_pos G hm)
    (abs_adjEigenvalue_le_largest G) k hk hs (sum_cube_eq_zero_of_triangleFree G hf)
  exact ⟨k, j, hj, hk, hj', hz⟩

/-- Equality forces rank exactly two on the whole adjacency matrix. -/
theorem triangleFree_rank_eq_two (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card)
    (he : Real.sqrt (graphPositiveEnergy G) = randicIndex G) :
    (G.adjMatrix ℂ).rank = 2 := by
  obtain ⟨k, j, hj, hk, hj', hz⟩ := triangleFree_eigenvalues G hf hm he
  have hp := largestAdjEigenvalue_pos G hm
  have hset : (univ.filter fun i => (G.isHermitian_adjMatrix ℂ).eigenvalues i ≠ 0) = {k,j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hi
      by_contra! h
      exact hi (hz i h.1 h.2)
    · rintro (rfl | rfl)
      · exact ne_of_eq_of_ne hk hp.ne'
      · exact ne_of_eq_of_ne hj' (neg_ne_zero.mpr hp.ne')
  rw [(G.isHermitian_adjMatrix ℂ).rank_eq_card_non_zero_eigs, Fintype.card_subtype, hset,
    card_pair hj.symm]

end PositiveSquareEnergy
