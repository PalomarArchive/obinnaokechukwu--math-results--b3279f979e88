module
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Dimension-one logarithmic normalization for Selberg's weights.
Compare Kedlaya, §14.2 and Exercise 14.4.4. We use the elementary
squarefree-part decomposition and only need an absolute constant. -/

@[expose] public section
namespace Patience.Sharp

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem tzSift_exists_squarefree_mul_sq {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℕ, Squarefree a ∧ 0 < b ∧ n = a * b ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n, 1, hs, by decide, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hpd⟩ := hs
    obtain ⟨m, hm⟩ := hpd
    have hm0 : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hm
      exact hn.ne' hm
    have hlt : m < n := by
      have hp2 := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hp.pos)
      rw [hm]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp2 hm0
    obtain ⟨a, b, ha, hb, hm'⟩ := ih m hlt hm0
    refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, ?_⟩
    rw [hm, hm']
    ring

private theorem tzSift_sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ s.image f, g x) ≤ ∑ a ∈ s, g (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hfa : f a ∈ s.image f
    · rw [insert_eq_of_mem hfa]
      exact ih.trans (le_add_of_nonneg_left (hg (f a)))
    · rw [sum_insert hfa]
      exact add_le_add_right ih _

private theorem tzSift_sum_inv_sq_range_bound (R : ℕ) (hR : 0 < R) :
    (∑ k ∈ range R, ((k : ℝ) + 1)⁻¹ ^ 2) ≤ 2 - (R : ℝ)⁻¹ := by
  induction R with
  | zero => omega
  | succ R ih =>
    rw [sum_range_succ]
    by_cases hz : R = 0
    · norm_num [hz]
    have hRp : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hRa : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hi : ((R : ℝ) + 1)⁻¹ ^ 2 ≤
        (R : ℝ)⁻¹ - ((R : ℝ) + 1)⁻¹ := by
      field_simp
      nlinarith only [hRp]
    push_cast
    linarith [ih (Nat.pos_of_ne_zero hz)]


private theorem tzSift_sum_inv_sq_le (R : ℕ) (hR : 0 < R) :
    (∑ b ∈ Icc 1 R, (b : ℝ)⁻¹ ^ 2) ≤ 2 := by
  have hshift :
      (∑ k ∈ range R, ((k : ℝ) + 1)⁻¹ ^ 2) = ∑ b ∈ Icc 1 R, (b : ℝ)⁻¹ ^ 2 := by
    refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk := mem_range.mp hk
      exact mem_Icc.mpr (by omega)
    · intro k _ l _ h
      omega
    · intro b hb
      obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
      exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
    · intro k _
      push_cast
      rfl
  rw [← hshift]
  exact (tzSift_sum_inv_sq_range_bound R hR).trans (sub_le_self _ (by positivity))

/-- The reciprocal-totient Selberg mass at the literal cutoff. -/
noncomputable def tzSiftSelbergMass (R : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 R, (μ a : ℝ)^2 / (a.totient : ℝ)

/-- Even the coarser squarefree-part estimate gives a genuine log-saving
normalization for dimension-one Selberg weights. -/
theorem tzSift_log_le_two_selbergMass (R : ℕ) (hR : 0 < R) :
    Real.log (R : ℝ) ≤ 2 * tzSiftSelbergMass R := by
  classical
  let A : Finset ℕ := (Icc 1 R).filter Squarefree
  let F : ℕ × ℕ → ℕ := fun x => x.1 * x.2 ^ 2
  have hsub : Icc 1 R ⊆ (A ×ˢ Icc 1 R).image F := by
    intro n hn
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hnR := (mem_Icc.mp hn).2
    obtain ⟨a, b, ha, hb, h⟩ := tzSift_exists_squarefree_mul_sq hn0
    have ha0 := Nat.pos_of_ne_zero ha.ne_zero
    have hab : a ≤ n := by
      rw [h]
      exact Nat.le_mul_of_pos_right a (pow_pos hb 2)
    have hbb : b ≤ n := by
      rw [h]
      exact (Nat.le_mul_of_pos_right b hb).trans (by
        simpa [pow_two] using Nat.le_mul_of_pos_left (b * b) ha0)
    exact mem_image.mpr ⟨(a, b), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0, hab.trans hnR⟩, ha⟩,
        mem_Icc.mpr ⟨hb, hbb.trans hnR⟩⟩, h.symm⟩
  have hmaj : (∑ a ∈ A, (a : ℝ)⁻¹) ≤ tzSiftSelbergMass R := by
    rw [tzSiftSelbergMass]
    change (∑ a ∈ (Icc 1 R).filter Squarefree, (a : ℝ)⁻¹) ≤ _
    rw [sum_filter]
    refine sum_le_sum fun a ha => ?_
    by_cases h : Squarefree a
    · have hh : |(μ a : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree h
      have hsq : (μ a : ℝ)^2 = 1 := by rw [← sq_abs, hh, one_pow]
      have hp : (0 : ℝ) < (a.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (show 0 < a from (mem_Icc.mp ha).1)
      have he : (a.totient : ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
      rw [ite_eq_left h, hsq, one_div]
      exact (inv_le_inv₀ (hp.trans_le he) hp).mpr he
    · simp [h, moebius_eq_zero_of_not_squarefree h]
  have hlog : Real.log (R : ℝ) ≤ ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
    have hh := log_le_harmonic_floor (R : ℝ) (by positivity)
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  have hsq := tzSift_sum_inv_sq_le R hR
  calc
    Real.log (R : ℝ) ≤ ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := hlog
    _ ≤ ∑ n ∈ (A ×ˢ Icc 1 R).image F, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ A ×ˢ Icc 1 R, ((F x : ℕ) : ℝ)⁻¹ :=
      tzSift_sum_image_le _ F _ (fun _ => by positivity)
    _ = (∑ a ∈ A, (a : ℝ)⁻¹) * ∑ b ∈ Icc 1 R, (b : ℝ)⁻¹ ^ 2 := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by simp [F, inv_pow, mul_comm]
    _ ≤ (tzSiftSelbergMass R) * 2 := by
      exact mul_le_mul hmaj hsq (sum_nonneg fun _ _ => by positivity)
        ((sum_nonneg fun _ _ => by positivity : 0 ≤ ∑ a ∈ A, (a : ℝ)⁻¹).trans hmaj)
    _ = _ := mul_comm _ _

end Patience.Sharp
