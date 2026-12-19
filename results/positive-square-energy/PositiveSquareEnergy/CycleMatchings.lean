module

public import PositiveSquareEnergy.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Matchings on the labelled cycle

An edge is labelled by its start i in the orientation i ↦ i + 1. A matching
therefore has no two cyclically consecutive starts. Its starts, ends and
uncovered vertices give the product decomposition used in `eq:match`.
-/

namespace PositiveSquareEnergy

open Finset

/-- All sets of pairwise disjoint forward edges on the cycle. -/
def cycleMatchings (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  univ.filter fun Q => ∀ i ∈ Q, i + 1 ∉ Q

variable {n : ℕ} [NeZero n]

/-- A vertex is uncovered when it is neither a start nor an end. -/
def cycleUncovered (Q : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i ∉ Q ∧ i - 1 ∉ Q

/-- The real contribution B in `eq:match`, with moduli w and diagonal a. -/
noncomputable def cycleMatchingSum (w a : Fin n → ℝ) : ℝ :=
  ∑ Q ∈ cycleMatchings n, (∏ i ∈ Q, w i ^ 2) * ∏ i ∈ cycleUncovered Q, a i

/-- Product of the entries traversed in the forward orientation. -/
noncomputable def cycleProduct (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∏ i, A i (i + 1)

@[simp] theorem mem_cycleMatchings {Q : Finset (Fin n)} :
    Q ∈ cycleMatchings n ↔ ∀ i ∈ Q, i + 1 ∉ Q := by
  simp [cycleMatchings]

@[simp] theorem mem_cycleUncovered {Q : Finset (Fin n)} {i : Fin n} :
    i ∈ cycleUncovered Q ↔ i ∉ Q ∧ i - 1 ∉ Q := by
  simp [cycleUncovered]

@[simp] theorem empty_mem_cycleMatchings : ∅ ∈ cycleMatchings n := by
  simp

private theorem disjoint_cycle_ends {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    Disjoint Q (Q.map (Equiv.addRight 1).toEmbedding) := by
  apply disjoint_left.mpr
  intro i hi he
  rw [mem_map_equiv] at he
  exact mem_cycleMatchings.mp hQ _ he (by simpa using hi)

private theorem cycleUncovered_eq (Q : Finset (Fin n)) :
    cycleUncovered Q = univ \ (Q ∪ Q.map (Equiv.addRight 1).toEmbedding) := by
  ext i
  simp [mem_map_equiv, sub_eq_add_neg]

/-- The two endpoints of each chosen edge are distinct from all other endpoints. -/
theorem card_cycleUncovered_add {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    (cycleUncovered Q).card + 2 * Q.card = n := by
  have hc := card_sdiff_add_card_eq_card (subset_univ (Q ∪ Q.map (Equiv.addRight 1).toEmbedding))
  rw [← cycleUncovered_eq, card_union_of_disjoint (disjoint_cycle_ends hQ), card_map,
    card_univ, Fintype.card_fin, ← two_mul] at hc
  exact hc

theorem card_cycleUncovered {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    (cycleUncovered Q).card = n - 2 * Q.card := by
  have he := card_cycleUncovered_add hQ
  omega

/-- Pair the two endpoint factors for each edge, leaving all uncovered factors once. -/
theorem prod_cycle_partition {M : Type*} [CommMonoid M] (f : Fin n → M)
    {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    ∏ i, f i = (∏ i ∈ Q, f i * f (i + 1)) * ∏ i ∈ cycleUncovered Q, f i := by
  rw [cycleUncovered_eq, ← prod_sdiff (f := f) (subset_univ (Q ∪ Q.map
    (Equiv.addRight 1).toEmbedding)), prod_union (disjoint_cycle_ends hQ), prod_map,
    prod_mul_distrib]
  exact mul_comm _ _

/-- The empty matching alone contributes a strictly positive product. -/
theorem cycleMatchingSum_pos (w a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    0 < cycleMatchingSum w a := by
  apply Finset.sum_pos'
  · intro Q _
    exact mul_nonneg (prod_nonneg fun i _ => sq_nonneg (w i))
      (prod_nonneg fun i _ => (ha i).le)
  · refine ⟨∅, empty_mem_cycleMatchings, ?_⟩
    rw [prod_empty, one_mul]
    exact prod_pos fun i _ => ha i

end PositiveSquareEnergy
