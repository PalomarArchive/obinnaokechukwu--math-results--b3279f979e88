module

public import WienerOrientations.DirectedDistance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Directed Wiener index, two-step charges (§2) and reachability inequality (§6). -/
namespace WienerOrientations

open Finset
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : Digraph V} [Fintype V]

def wiener (D : Digraph V) : ℕ := ∑ x, ∑ y, distance D x y

def excess (D : Digraph V) : ℕ :=
  ∑ x, ∑ y, if 2 ≤ distance D x y then distance D x y else 0

def reachableCount (D : Digraph V) : ℕ :=
  ∑ x, ∑ y, if distance D x y = 0 then 0 else 1

def edgeCount (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

theorem wiener_reverse (D : Digraph V) : wiener (reverse D) = wiener D := by
  unfold wiener
  simp_rw [distance_reverse]
  exact sum_comm

theorem excess_reverse (D : Digraph V) : excess (reverse D) = excess D := by
  unfold excess
  simp_rw [distance_reverse]
  exact sum_comm

theorem count_one (h : Orients G D) :
    (∑ x, ∑ y, if distance D x y = 1 then 1 else 0) = edgeCount G := by
  classical
  let a := fun (x y : V) => if distance D x y = 1 then 1 else (0 : ℕ)
  have point : ∀ x y, (if G.Adj x y then 1 else (0 : ℕ)) = a x y + a y x := by
    intro x y
    simp only [a, distance_eq_one_iff h, h.support x y]
    by_cases he : D.Adj x y
    · simp [he, h.asymmetric he]
    · simp [he]
  have double := G.two_mul_card_edgeFinset
  rw [card_filter, Fintype.sum_prod_type] at double
  change 2 * edgeCount G = ∑ x, ∑ y, if G.Adj x y then 1 else 0 at double
  simp_rw [point, sum_add_distrib] at double
  have sw : (∑ x, ∑ y, a y x) = ∑ x, ∑ y, a x y := sum_comm
  rw [sw] at double
  change (∑ x, ∑ y, a x y) = edgeCount G
  omega

theorem wiener_decomposition (h : Orients G D) :
    wiener D = edgeCount G + excess D := by
  unfold wiener excess
  rw [← count_one h, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> omega

theorem charge_two_steps (h : Orients G D) (pairs : Finset (V × V))
    (hw : ∀ p ∈ pairs, ¬G.Adj p.1 p.2 ∧ ∃ z, D.Adj p.1 z ∧ D.Adj z p.2) :
    2 * pairs.card ≤ excess D := by
  unfold excess
  rw [← Fintype.sum_prod_type']
  let f : V × V → ℕ := fun p =>
    if 2 ≤ distance D p.1 p.2 then distance D p.1 p.2 else 0
  have hp : ∀ p ∈ pairs, f p = 2 := by
    intro p hp
    obtain ⟨ha, z, h₁, h₂⟩ := hw p hp
    simp [f, distance_two h h₁ h₂ ha]
  calc
    2 * pairs.card = ∑ p ∈ pairs, f p := by rw [sum_eq_card_nsmul hp, smul_eq_mul, mul_comm]
    _ ≤ ∑ p, f p := sum_le_sum_of_subset (subset_univ _)

private theorem reachability_slack (h : Orients G D) :
    wiener D + edgeCount G = 2 * reachableCount D + ∑ x, ∑ y, (distance D x y - 2) := by
  unfold wiener reachableCount
  rw [← count_one h, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> omega

theorem reachability_lower (h : Orients G D) :
    2 * reachableCount D ≤ wiener D + edgeCount G := by
  rw [reachability_slack h]
  omega

theorem reachability_equality (h : Orients G D) :
    wiener D + edgeCount G = 2 * reachableCount D ↔ ∀ x y, distance D x y ≤ 2 := by
  rw [reachability_slack h]
  simp [Nat.sub_eq_zero_iff_le]

end
end WienerOrientations
