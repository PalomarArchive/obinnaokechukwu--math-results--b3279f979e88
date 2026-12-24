module
public import Patience.UpperFairCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # No cancellation among signed distinct powers -/
open Finset
open scoped BigOperators
namespace Patience.Fair

public theorem geometric_sum_le {b : ℝ} (hb : 2≤b) (n : ℕ) :
    ∑ i ∈ range n,b^i ≤ b^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith only [ih,mul_nonneg (pow_nonneg (by linarith : 0≤b) n) (sub_nonneg.mpr hb)]

/-- The largest signed power strictly dominates all the smaller powers. -/
public theorem signed_powers_ne_zero {α : Type*} (T : Finset α) (hn : T.Nonempty)
    (e : α → ℕ) (he : Set.InjOn e T) (a : α → ℝ) (ha : ∀ i ∈ T, |a i|=1)
    (b : ℝ) (hb : 2≤b) : ∑ i ∈ T,a i*b^(e i) ≠ 0 := by
  classical
  obtain ⟨j,hj,hm⟩ := T.exists_max_image e hn
  let S := T.erase j
  have hsub : S.image e ⊆ range (e j) := by
    intro t ht; obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have h := mem_erase.mp hi
    exact mem_range.mpr (lt_of_le_of_ne (hm i h.2) (fun eq => h.1 (he h.2 hj eq)))
  have hsum : |∑ i ∈ S,a i*b^(e i)| ≤ b^(e j)-1 := by
    calc
      _ ≤ ∑ i ∈ S,|a i*b^(e i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S,b^(e i) := sum_congr rfl fun i hi => by
        rw [abs_mul,ha i (mem_erase.mp hi).2,abs_of_nonneg (pow_nonneg (by linarith : 0≤b) _),one_mul]
      _ = ∑ t ∈ S.image e,b^t := (sum_image (fun i hi j hj eq => he (mem_erase.mp hi).2 (mem_erase.mp hj).2 eq)).symm
      _ ≤ ∑ i ∈ range (e j), b^i := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (by linarith) _)
      _ ≤ _ := geometric_sum_le hb _
  intro hzero
  have hz : (∑ i ∈ S,a i*b^(e i)) + a j*b^(e j) = 0 := (sum_erase_add T _ hj).trans hzero
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul,ha j hj,abs_of_nonneg (pow_nonneg (by linarith : 0≤b) _),one_mul] at hsum
  linarith

end Patience.Fair
