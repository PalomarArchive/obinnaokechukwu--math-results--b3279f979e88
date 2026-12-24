module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The exact O(1) divisibility remainder in the Selberg sieve on an interval.
See Kedlaya, *Analytic Number Theory*, §13.2, Theorem 13.1. -/

@[expose] public section
namespace Patience.Sharp

open Finset

/-- Floor-difference count for the finite interval U < n ≤ U+V. -/
theorem tzSiftInterval_card_dvd (U V d : ℕ) :
    ((Ioc U (U + V)).filter (fun n => d ∣ n)).card = (U + V) / d - U / d := by
  have hsub : (Ioc 0 U).filter (fun n => d ∣ n) ⊆
      (Ioc 0 (U + V)).filter (fun n => d ∣ n) := by
    intro x hx
    simp only [mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.trans (Nat.le_add_right _ _)⟩, hx.2⟩
  have heq : (Ioc U (U + V)).filter (fun n => d ∣ n) =
      (Ioc 0 (U + V)).filter (fun n => d ∣ n) \
        (Ioc 0 U).filter (fun n => d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    by_cases hn : n ≤ U <;> by_cases hd : d ∣ n <;> omega
  rw [heq, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

/-- The exact interval multiple count differs from V/d by at most one. -/
theorem tzSiftInterval_dvd_remainder (U V d : ℕ) (hd : 0 < d) :
    |(((Ioc U (U + V)).filter (fun n => d ∣ n)).card : ℝ) - (V : ℝ) / d| ≤ 1 := by
  rw [tzSiftInterval_card_dvd, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right U V))]
  have hDa : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha := Nat.mod_add_div U d
  have hb := Nat.mod_add_div (U + V) d
  have ha' : (U % d : ℕ) < d := Nat.mod_lt _ hd
  have hb' : ((U + V) % d : ℕ) < d := Nat.mod_lt _ hd
  have hca : ((U % d : ℕ) : ℝ) + (d : ℝ) * ((U / d : ℕ) : ℝ) = U := by exact_mod_cast ha
  have hcb : (((U + V) % d : ℕ) : ℝ) +
      (d : ℝ) * (((U + V) / d : ℕ) : ℝ) = (U : ℝ) + V := by exact_mod_cast hb
  have hca' : ((U % d : ℕ) : ℝ) < d := by exact_mod_cast ha'
  have hcb' : (((U + V) % d : ℕ) : ℝ) < d := by exact_mod_cast hb'
  rw [abs_le]
  constructor
  · have h : (V : ℝ) / d ≤
        (((U + V) / d : ℕ) : ℝ) - (U / d : ℕ) + 1 :=
      (div_le_iff₀ hDa).2 (by nlinarith [show 0 ≤ ((U % d : ℕ) : ℝ) by positivity])
    linarith
  · have h : (((U + V) / d : ℕ) : ℝ) - (U / d : ℕ) - 1 ≤ (V : ℝ) / d :=
      (le_div_iff₀ hDa).2
        (by nlinarith [show 0 ≤ (((U + V) % d : ℕ) : ℝ) by positivity])
    linarith

end Patience.Sharp
