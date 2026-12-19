module

public import UniqueSums.Explicit
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Counting base-four clusters
Each lower block of length l has 2^l explicit choices.  Adding a 1 above
all occupied base-four digits preserves the zero-one digit constraint. -/

namespace UniqueSums

theorem high_bit_insert {u : ℕ} (hu : u ∈ CantorFour) {d : ℕ} (hs : u < 4^d) :
    4^d + u ∈ CantorFour := by
  have eq : (4:ℕ)^d = 2^(2*d) := by rw [pow_mul]; norm_num
  rw [eq] at hs ⊢
  intro j hj
  rw [← Nat.mul_one (2^(2*d)), Nat.testBit_two_pow_mul_add 1 hs j]
  split
  · exact hu j hj
  · apply Bool.eq_false_iff.mpr
    intro hh
    have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
    obtain ⟨j',hj'⟩ := hj
    omega

/-- Explicitly enumerated choices with digits in the lowest l base-four places. -/
def lowerChoices : ℕ → Finset ℕ
  | 0 => {0}
  | l+1 => lowerChoices l ∪ (lowerChoices l).image ((4^l)+·)

theorem lowerChoices_spec (l : ℕ) : ∀ u ∈ lowerChoices l, u < 4^l ∧ u ∈ CantorFour := by
  induction l with
  | zero =>
    intro u hu
    simp [lowerChoices] at hu
    subst u
    exact ⟨by decide, fun j _ => by simp⟩
  | succ l ih =>
    intro u hu
    rcases Finset.mem_union.mp hu with hlo | hhi
    · obtain ⟨lt',mem⟩ := ih u hlo
      exact ⟨by rw [pow_succ]; omega,mem⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hhi
      obtain ⟨lt',mem⟩ := ih v hv
      exact ⟨by rw [pow_succ]; omega, high_bit_insert mem lt'⟩

theorem lowerChoices_card (l : ℕ) : (lowerChoices l).card = 2^l := by
  induction l with
  | zero => simp [lowerChoices]
  | succ l ih =>
    unfold lowerChoices
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (by
      intro a b h; exact Nat.add_left_cancel h), ih, pow_succ]
    · omega
    · apply Finset.disjoint_left.mpr
      intro u h1 h2
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h2
      have := (lowerChoices_spec l _ h1).1
      omega

/-- Every real y≥1 has at least sqrt(y)/2 distinct available Cantor digits ≤y. -/
theorem many_lower_choices {y : ℝ} (hy : 1 ≤ y) :
    ∃ T : Finset ℕ, Real.sqrt y/2 ≤ T.card ∧
      ∀ u ∈ T, u ∈ CantorFour ∧ (u:ℝ) ≤ y := by
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near hy (by norm_num : (1:ℝ)<4)
  refine ⟨lowerChoices l, ?_, ?_⟩
  · rw [lowerChoices_card]
    push_cast
    have he : (4:ℝ)^l = ((2:ℝ)^l)^2 := by rw [← pow_mul, Nat.mul_comm l 2, pow_mul]; norm_num
    rw [pow_succ,he] at hl'
    have h := Real.sq_sqrt (by linarith : 0 ≤ y)
    have hpos : 0 < (2:ℝ)^l := by positivity
    nlinarith [Real.sqrt_nonneg y]
  · intro u hu
    obtain ⟨lt',mem⟩ := lowerChoices_spec l u hu
    exact ⟨mem, (by exact_mod_cast lt'.le : (u:ℝ) ≤ 4^l).trans hl⟩

end UniqueSums
