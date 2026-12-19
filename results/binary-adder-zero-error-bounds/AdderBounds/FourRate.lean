module

public import AdderBounds.FourCode
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Exact four-sender rate
For the strict threshold it suffices to use three odd powers of the
logarithm series after scaling by 2^707. All constants are rational.
-/
namespace AdderBounds.Four

private theorem scale_integer : 148834731 * 2^707 < size * 100000000 := by
  rw [size, weights.1, weights.2.1, weights.2.2]
  decide +kernel

private theorem scale_real :
    (148834731 / 100000000 : ℝ) * 2^707 < size := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
  exact_mod_cast scale_integer

private theorem log_fraction :
    (7171 / 12500 : ℝ) < Real.logb 2 (148834731 / 100000000) := by
  let z : ℝ := 48834731 / 248834731
  have hz : (1 + z) / (1 - z) = 148834731 / 100000000 := by norm_num [z]
  have hs := Real.sum_range_le_log_div (by norm_num [z] : 0 ≤ z)
    (by norm_num [z] : z < 1) 3
  rw [hz] at hs
  norm_num [Finset.sum_range_succ, z] at hs
  rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith only [hs, Real.log_two_lt_d9]

private theorem from_ratio {y : ℝ} (hy : (148834731 / 100000000 : ℝ) * 2^707 < y) :
    1.7514200 < Real.logb 2 y / 404 := by
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) hy
  have h2 : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, h2] at h
  norm_num at h
  linarith only [log_fraction, h]

theorem threshold : 1.7514200 < Real.logb 2 size / 404 := from_ratio scale_real

theorem four_lower : 1.7514200 < capacity 4 := by
  apply lt_of_lt_of_le threshold
  have h := lower_transfer (by decide : 0 < 404) code valid.1
  rw [rate_eq_log_card valid.1, valid.2] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end AdderBounds.Four
