module
public import Patience.ButsonSmoothCount
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact degree-one circle integral for the friable representation count

This is the circle-method identity at the start of Drappeau–Shao §8,
for `k = 1`, `s = 3` and `x = N`. It makes no estimates for any arc. -/

@[expose] public section
namespace Patience.Sharp

open Finset MeasureTheory
open scoped Interval
noncomputable section

/-- The real-argument additive character `e(t) = exp(2πit)`. -/
def smoothCircleChar (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)

private theorem smoothCircleChar_add (t u : ℝ) :
    smoothCircleChar (t + u) = smoothCircleChar t * smoothCircleChar u := by
  simp only [smoothCircleChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem smoothCircleChar_continuous : Continuous smoothCircleChar := by
  unfold smoothCircleChar
  fun_prop

/-- Integral orthogonality on `[0, 1]` at integer frequencies. -/
theorem smoothCircleChar_integer_integral (n : ℤ) :
    (∫ θ : ℝ in (0 : ℝ)..1, smoothCircleChar (n * θ)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, smoothCircleChar]
  rw [ite_eq_right hn]
  let c : ℂ := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  calc
    _ = ∫ θ : ℝ in (0 : ℝ)..1, Complex.exp (c * θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [smoothCircleChar, c, Complex.ofReal_mul, Complex.ofReal_intCast]
      congr 1
      ring
    _ = 0 := by
      rw [integral_exp_mul_complex hc]
      simp [c]

/-- The classical degree-one friable exponential sum with cutoff `N`. -/
def smoothCircleWave (N : ℕ) (y θ : ℝ) : ℂ :=
  ∑ a ∈ friables N y, smoothCircleChar ((a : ℝ) * θ)

private theorem smoothCircle_expand (S : Finset ℕ) (N : ℕ) (θ : ℝ) :
    smoothCircleChar (-(N : ℝ) * θ) *
      (∑ a ∈ S, smoothCircleChar ((a : ℝ) * θ)) ^ 3 =
      ∑ u ∈ S ×ˢ (S ×ˢ S),
        smoothCircleChar (↑((u.1 + u.2.1 + u.2.2 : ℕ) - (N : ℤ)) * θ) := by
  simp only [pow_succ, pow_zero, one_mul, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [← smoothCircleChar_add]
  congr 1
  push_cast
  ring

/-- The exact unweighted circle-method count for the actual positive
friable set and all thresholds `y`. -/
theorem smooth_triples_circle (N : ℕ) (y : ℝ) :
    ((smoothTriples N y).card : ℂ) =
      ∫ θ : ℝ in (0 : ℝ)..1,
        smoothCircleChar (-(N : ℝ) * θ) * (smoothCircleWave N y θ) ^ 3 := by
  classical
  simp only [smoothCircleWave, smoothCircle_expand]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [smoothCircleChar_integer_integral, sub_eq_zero, Nat.cast_inj]
    rw [← Finset.sum_filter]
    simp [smoothTriples]
  · intro u _
    exact (smoothCircleChar_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

end
end Patience.Sharp
