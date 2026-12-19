module

public import AdderBounds.Activity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! # The local count in the nearly balanced orientation lemma
Splice a single pair of incident ends. Summing over the ordered
pairs charges each nearly balanced orientation the same number of times.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph

def central (j : ℕ) := binMass j (j / 2)
def targetCount (j : ℕ) : ℝ := if j % 2 = 0 then 1 else 2
def budget (j : ℕ) := targetCount j * central j
def balance (j : ℕ) (z : ℤ) : Prop := z^2 = (j % 2 : ℕ)
def charge (j : ℕ) : ℝ := (j : ℝ)^2 - (j % 2 : ℕ)

lemma central_nonneg (j : ℕ) : 0 ≤ central j := by
  unfold central binMass
  positivity

lemma targetCount_pos (j : ℕ) : 0 < targetCount j := by
  unfold targetCount
  split <;> norm_num

lemma budget_nonneg (j : ℕ) : 0 ≤ budget j :=
  mul_nonneg (targetCount_pos j).le (central_nonneg j)

lemma budget_small (j : ℕ) (h : j ≤ 1) : budget j = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;>
    norm_num [budget, targetCount, central, binMass]

theorem central_antitone : Antitone central := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : (n+1).choose ((n+1)/2) ≤ 2 * (n.choose (n/2)) := by
    cases h : (n+1)/2 with
    | zero =>
      simp only [Nat.choose_zero_right]
      have := Nat.choose_pos (Nat.div_le_self n 2)
      omega
    | succ k =>
      rw [Nat.choose_succ_succ, two_mul]
      exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  unfold central binMass
  rw [pow_succ, ← div_div]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity), mul_comm]
  exact_mod_cast hc

theorem budget_two (j : ℕ) : budget (j+2) ≤ budget j := by
  have ht : targetCount (j+2) = targetCount j := by
    unfold targetCount
    rw [show (j+2)%2 = j%2 by omega]
  unfold budget
  rw [ht]
  exact mul_le_mul_of_nonneg_left (central_antitone (by omega)) (targetCount_pos _).le

private lemma choose_two (j : ℕ) :
    (j+2).choose ((j+2)/2) * ((j/2+1) * (j+1-j/2)) =
    (j+2) * (j+1) * j.choose (j/2) := by
  rw [show (j+2)/2 = j/2+1 by omega, ← mul_assoc, ← Nat.add_one_mul_choose_eq (j+1),
    mul_assoc, ← Nat.choose_mul_succ_eq]
  ring

theorem charge_budget (j : ℕ) :
    charge (j+2) * budget (j+2) = ((j:ℝ)+2) * (j+1) * budget j := by
  have ht : targetCount (j+2) = targetCount j := by
    unfold targetCount
    rw [show (j+2)%2 = j%2 by omega]
  have hc : (((j+2).choose ((j+2)/2) : ℕ) : ℝ) *
      ((((j/2+1) * (j+1-j/2) : ℕ)) : ℝ) =
      ((j : ℝ)+2) * (j+1) * (j.choose (j/2) : ℝ) := by
    exact_mod_cast choose_two j
  have hw : charge (j+2) = 4 * ((((j/2+1) * (j+1-j/2) : ℕ)) : ℝ) := by
    unfold charge
    rw [show (j+2)%2 = j%2 by omega, Nat.cast_mul, Nat.cast_sub (by omega : j/2 ≤ j+1)]
    push_cast
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have hj : (j:ℝ) = 2 * ((j/2 : ℕ) : ℝ) := by
        exact_mod_cast (show j = 2*(j/2) by omega)
      rw [h, hj]
      push_cast
      ring
    · have hj : (j:ℝ) = 2 * ((j/2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show j = 2*(j/2)+1 by omega)
      rw [h, hj]
      push_cast
      ring
  unfold budget central binMass
  rw [ht, hw, pow_add]
  linear_combination (targetCount j / 2^j) * hc

theorem opposites {E : Type} (J : Finset E) (c : E → ℤ) (hc : ∀ e ∈ J, c e = 1 ∨ c e = -1)
    (h : balance J.card (∑ e ∈ J, c e)) :
    (∑ e ∈ J, ∑ f ∈ J, if c e ≠ c f then (2:ℝ) else 0) = charge J.card := by
  have hh : (∑ e ∈ J, (c e : ℝ))^2 = ((J.card % 2 : ℕ) : ℝ) := by
    unfold balance at h
    simpa only [Int.cast_pow, Int.cast_sum, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h
  unfold charge
  rw [← hh, sq, sq, sum_mul_sum]
  have hu : (J.card : ℝ) * J.card = ∑ _e ∈ J, ∑ _f ∈ J, (1:ℝ) := by simp
  rw [hu, ← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f hf => ?_
  rcases hc e he with h₁ | h₁ <;> rcases hc f hf with h₂ | h₂ <;>
    norm_num [h₁, h₂]

end AdderBounds.Graph
