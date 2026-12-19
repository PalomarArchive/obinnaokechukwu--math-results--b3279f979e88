module

public import GraphSpectrum.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Exact numerical losses for the pentagon

The powers are compared by integer arithmetic after clearing the
fractional exponents. In particular the tag sizes and both rational
choices of p are fixed, with no decimal approximations.
-/

namespace GraphSpectrum

private theorem loss_power (k m : ℕ) (hk : 0 < k) :
    loss (3/2) 2 m (((k : ℝ)+1) / k) ^ (k+1) =
      (3:ℝ)/2 * (1 + 2 * (m : ℝ) ^ (-1 / (k : ℝ))) ^ k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : 1 - ((k : ℝ)+1)/k = -1 / k := by field_simp; ring
  have h₂ : (1 - 1 / (((k : ℝ)+1)/k)) * ((k+1 : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
    ring
  have h₃ : (1 / (((k : ℝ)+1)/k)) * ((k+1 : ℕ) : ℝ) = k := by
    push_cast
    field_simp
  unfold loss
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/2),
    ← Real.rpow_mul_natCast (by positivity),h₁,h₂,h₃,Real.rpow_one,Real.rpow_natCast]
  norm_num

private theorem sqrt_power (k : ℕ) : (Real.sqrt 5 / 2)^(2*k) = ((5:ℝ)/4)^k := by
  rw [pow_mul,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem loss24_exact : loss (3/2) 2 (2^24) (5/4) ^ 5 = (3:ℝ)/2 * (33/32)^4 := by
  have h : ((↑(2^24 : ℕ) : ℝ) ^ (-1 / (4:ℝ))) = 1/64 := by
    have hn : (↑(2^24 : ℕ) : ℝ) = (64:ℝ)^4 := by norm_num
    rw [hn,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 64)]
    norm_num [Real.rpow_neg_one]
  have e := loss_power 4 (2^24) (by decide)
  rw [show (↑(4 : ℕ) : ℝ) = 4 by norm_num,h] at e
  norm_num at e ⊢
  exact e

theorem loss24_gap :
    ((5:ℝ)/4)^5 - loss (3/2) 2 (2^24) (5/4)^10 = 764095235831/2^42 := by
  change ((5:ℝ)/4)^5 - loss (3/2) 2 (2^24) (5/4)^(5*2 : ℕ) = _
  rw [pow_mul (loss _ _ _ _),loss24_exact]
  norm_num

theorem loss24 : loss (3/2) 2 (2^24) (5/4) < Real.sqrt 5 / 2 := by
  apply lt_of_pow_lt_pow_left₀ (2*5) (by positivity)
  rw [sqrt_power]
  apply sub_pos.mp
  rw [show 2*5 = (10:ℕ) from rfl,loss24_gap]
  positivity

theorem loss22_bound :
    loss (3/2) 2 (2^22) (4/3)^4 < (3:ℝ)/2 * (81/80)^3 := by
  have h : ((↑(2^22 : ℕ) : ℝ) ^ (-1 / (3:ℝ))) < 1/160 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num [Real.rpow_neg_one]
  have e := loss_power 3 (2^22) (by decide)
  rw [show (↑(3 : ℕ) : ℝ) = 3 by norm_num,show (3:ℝ)+1 = 4 by norm_num] at e
  rw [e]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply pow_lt_pow_left₀ _ (by positivity) (by decide)
  linarith

theorem loss22 : loss (3/2) 2 (2^22) (4/3) < Real.sqrt 5 / 2 := by
  apply lt_of_pow_lt_pow_left₀ (2*2) (by positivity)
  rw [sqrt_power]
  apply loss22_bound.trans
  norm_num

theorem pentagon_quotient : (5:ℝ)/2 / Real.sqrt 5 = Real.sqrt 5 / 2 := by
  rw [div_eq_iff (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 5)).ne',
    div_mul_eq_mul_div,← sq,Real.sq_sqrt (by norm_num)]

end GraphSpectrum
