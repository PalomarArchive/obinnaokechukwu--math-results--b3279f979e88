module

public import PositiveSquareEnergy.Cost

@[expose] public section

/-!
# Multiplicities and costs in vertex-deletion sums

Each vertex survives n−1 deletions and each ordered distinct pair survives n−2.
The calculation of the right side of `eq:trial` works for arbitrary real
coefficients, so it also applies to the second trial family in §4.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*} [DecidableEq V]

/-- A given index is present in exactly card S − 1 deletions. -/
theorem sum_erase_single (S : Finset V) (f : V → ℝ) :
    (∑ x ∈ S, ∑ u ∈ S.erase x, f u) = ((S.card : ℝ) - 1) * ∑ u ∈ S, f u := by
  calc
    _ = ∑ x ∈ S, ((∑ u ∈ S, f u) - f x) := by
      exact sum_congr rfl fun x hx => sum_erase_eq_sub hx
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring

/-- An ordered pair of distinct indices is present in exactly card S − 2 deletions. -/
theorem sum_erase_pairs (S : Finset V) (f : V → V → ℝ) :
    (∑ x ∈ S, ∑ u ∈ S.erase x, ∑ v ∈ (S.erase x).erase u, f u v) =
      ((S.card : ℝ) - 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, f u v := by
  calc
    _ = ∑ u ∈ S, ∑ x ∈ S.erase u, ∑ v ∈ (S.erase x).erase u, f u v := by
      apply sum_comm'
      intro x u
      simp only [mem_erase]
      exact ⟨fun ⟨hx, hux, hu⟩ => ⟨⟨hux.symm, hx⟩, hu⟩,
        fun ⟨⟨hxu, hx⟩, hu⟩ => ⟨hx, hxu.symm, hu⟩⟩
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      calc
        _ = ∑ x ∈ S.erase u, ∑ v ∈ (S.erase u).erase x, f u v := by
          refine sum_congr rfl fun x _ => ?_
          rw [erase_right_comm]
        _ = _ := by
          rw [sum_erase_single, card_erase_of_mem hu,
            Nat.cast_sub (card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
          ring

variable [Fintype V]

/-- The two orientations of each edge contribute the same constant. -/
theorem sum_adj_erase (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    (∑ u, ∑ v ∈ univ.erase u, if G.Adj u v then c else 0) =
      2 * (G.edgeFinset.card : ℝ) * c := by
  have row (u : V) : (∑ v ∈ univ.erase u, if G.Adj u v then c else 0) =
      (G.degree u : ℝ) * c := by
    rw [sum_erase univ (f := fun v => if G.Adj u v then c else 0) (by simp),
      ← sum_filter, ← G.neighborFinset_eq_filter, sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have degrees : (∑ u, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [row]
  rw [← sum_mul, degrees]

omit [Fintype V] in
/-- Count both orientations of the edges inside a finite vertex subset. -/
theorem sum_adj_erase_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : ℝ) :
    (∑ u ∈ S, ∑ v ∈ S.erase u, if G.Adj u v then c else 0) =
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) * c := by
  rw [← sum_adj_erase (G.induce (S : Set V)) c]
  rw [← sum_coe_sort S]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_erase S (f := fun v => if G.Adj u v then c else 0) (by simp),
    ← sum_coe_sort S, sum_erase univ
      (f := fun v => if (G.induce (S : Set V)).Adj u v then c else 0) (by simp)]
  rfl

/-- Pass a uniform bound to the infimum, even when the multiplier is zero. -/
theorem le_mul_attachmentInf_of_forall_cost (G : SimpleGraph V) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ R : Realization G, b ≤ a * R.cost) :
    b ≤ a * attachmentInf G := by
  have hne : Nonempty (Realization G) := realization_nonempty G
  rcases ha.eq_or_lt with he | hp
  · simpa [← he] using h hne.some
  · rw [← div_le_iff₀' hp]
    exact le_ciInf fun R => (div_le_iff₀' hp).mpr (h R)

/-- The slack in the edge estimate of `lem:both` is (x−(n−2)h)². -/
theorem deletion_sq_le (n x h : ℝ) :
    (n - 2) * (x + h) ^ 2 ≤ (n - 1) * (x ^ 2 + (n - 2) * h ^ 2) := by
  have hs := sq_nonneg (x - (n - 2) * h)
  linarith only [hs]

/-- Sum the trial right sides at a common h for arbitrary residuals and pair entries. -/
theorem sum_trial_rhs_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → ℝ) (ξ : V → V → ℝ) (h : ℝ) :
    (∑ x : V, ((∑ u ∈ univ.erase x, r u) +
      ∑ u ∈ univ.erase x, ∑ v ∈ (univ.erase x).erase u,
        (ξ u v + if G.Adj u v then h else 0) ^ 2)) ≤
      ((Fintype.card V : ℝ) - 1) *
        ((∑ u, r u) + (∑ u, ∑ v ∈ univ.erase u, ξ u v ^ 2) +
          2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  let n := (Fintype.card V : ℝ)
  have point (u v : V) : (n - 2) * (ξ u v + if G.Adj u v then h else 0) ^ 2 ≤
      (n - 1) * (ξ u v ^ 2 + if G.Adj u v then (n - 2) * h ^ 2 else 0) := by
    by_cases huv : G.Adj u v
    · simpa only [ite_eq_left huv] using deletion_sq_le n (ξ u v) h
    · simpa [huv] using deletion_sq_le n (ξ u v) 0
  rw [sum_add_distrib, sum_erase_single, sum_erase_pairs, card_univ]
  have pairs := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ.erase u) fun v _ => point u v
  simp_rw [← mul_sum, sum_add_distrib] at pairs
  rw [sum_adj_erase] at pairs
  dsimp [n] at pairs
  linarith only [pairs]

/-- For a realization, the unperturbed contribution is exactly its net cost. -/
theorem Realization.sum_trial_rhs_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : Realization G) (h : ℝ) :
    (∑ x : V, ((∑ u ∈ univ.erase x, R.residual u) +
      ∑ u ∈ univ.erase x, ∑ v ∈ (univ.erase x).erase u,
        (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2)) ≤
      ((Fintype.card V : ℝ) - 1) *
        (R.cost + 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  rw [R.cost_eq_sum]
  exact PositiveSquareEnergy.sum_trial_rhs_le G R.residual R.blockNorm h

/-- The choice h = f/D in the proof of `eq:global`. -/
theorem optimize_deletion_bound {n D f s : ℝ} (hD : 0 < D) (hf : 0 ≤ f)
    (h : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 2 * s ≤ (n - 1) * (f + D * t ^ 2)) :
    s ≤ (n - 1) * (D * f / (D + f)) := by
  have hs := h (f / D) (div_nonneg hf hD.le)
  have hp : 0 < (1 + f / D) ^ 2 := by positivity
  calc
    _ ≤ ((n - 1) * (f + D * (f / D) ^ 2)) / (1 + f / D) ^ 2 := by
      exact (le_div_iff₀' hp).mpr hs
    _ = _ := by
      have hd : 0 < D + f := by positivity
      field_simp

end PositiveSquareEnergy
