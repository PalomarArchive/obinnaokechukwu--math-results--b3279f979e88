module
public import Patience.ButsonMinorPointTZSieveOptimized
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Fixed-character, finite pre-sifted inequality for the prime-polynomial
mean-square step of Thorner–Zaman §5. The Selberg sieve proof gives a
coarser additive cutoff cost than their all-character optimal result,
but preserves the logarithmic saving in arbitrary real windows. -/

@[expose] public section
namespace Patience.Sharp

open Finset

/-- A genuine fixed-character finite pre-sifted window, valid for all
complex coefficients on any subset of the rough support. -/
theorem tzSiftCharacter_window {r R : ℕ} (χ : DirichletCharacter ℂ r) (hR : 2 ≤ R)
    (U V : ℝ) (hU : 0 ≤ U) (hUV : U ≤ V)
    (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, U < (n : ℝ) ∧ (n : ℝ) ≤ V ∧
      ∀ p : ℕ, p.Prime → p ∣ n → R < p) :
    Real.log (R : ℝ) * ‖∑ n ∈ S, a n * χ (n : ZMod r)‖ ^ 2 ≤
      2 * (V - U + (1 + (R : ℝ)^5)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  have hV : 0 ≤ V := hU.trans hUV
  let u : ℕ := ⌊U⌋₊
  let v : ℕ := ⌊V⌋₊
  have huv : u ≤ v := Nat.floor_mono hUV
  have huv' : u + (v - u) = v := Nat.add_sub_of_le huv
  have hSsub : S ⊆ tzSiftedWindow u (v - u) R := by
    intro n hn
    obtain ⟨hl, hh, hp⟩ := hS n hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hU).mpr hl, ?_⟩, hp⟩
    rw [huv']
    exact (Nat.le_floor_iff hV).mpr hh
  have hwidth : ((v - u : ℕ) : ℝ) ≤ V - U + 1 := by
    rw [Nat.cast_sub huv]
    have hlow : U < (u : ℝ) + 1 := Nat.lt_floor_add_one U
    have hupp : (v : ℝ) ≤ V := Nat.floor_le hV
    linarith
  have hlog : 0 ≤ Real.log (R : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hg : ‖∑ n ∈ S, a n * χ (n : ZMod r)‖ ≤ ∑ n ∈ S, ‖a n‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun n => ‖a n‖)
  have hs :
      ‖∑ n ∈ S, a n * χ (n : ZMod r)‖ ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans hcs
  have hsc : (S.card : ℝ) ≤ (tzSiftedWindow u (v - u) R).card := by
    exact_mod_cast card_le_card hSsub
  have hsc' := (mul_le_mul_of_nonneg_left hsc hlog).trans
    (tzSiftedWindow_log_card_bound u (v - u) R hR)
  have hpos : 0 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ Real.log (R : ℝ) * ((S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs hlog
    _ = (Real.log (R : ℝ) * (S.card : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (hsc'.trans ?_) hpos
      linarith [show 0 ≤ (R : ℝ)^5 by positivity]

end Patience.Sharp
