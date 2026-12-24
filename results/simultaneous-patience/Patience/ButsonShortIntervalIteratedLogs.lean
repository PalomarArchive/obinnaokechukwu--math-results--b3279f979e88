module
/-
Adapted from Butson Towers, commit 6e57f674312be145bea45dc99ca57f6bf7a66183.
MIT License

Copyright (c) 2020 Sasha Kolpakov
Copyright (c) 2026 OpenAI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Patience.ButsonShortIntervalLogGrowth
public import Patience.ButsonShortIntervalOrders

@[expose] public section

namespace ButsonTowers.ShortIntervalBound
open Filter ShortIntervalLengths
open scoped Topology

/-- The iterated-logarithm formulation of the gap corollary. The binary
logarithm is iterated r times before taking the power ε. -/
theorem iterated_log_gap {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, HadamardExists n ∧ x < n ∧ (n:ℝ) - x ≤ ((Real.logb 2)^[r] x)^ε := by
  obtain ⟨C, gap⟩ := hadamard_orders_in_short_intervals smooth
  obtain ⟨k, hk⟩ := exists_nat_ge (1/ε)
  have hkε : 1 ≤ (k:ℝ)*ε := (div_le_iff₀ hε).mp hk
  filter_upwards [eventually_gap_pow_le_iterated_log C k r, eventually_ge_atTop (0:ℝ)] with x hx hpos
  obtain ⟨n, hH, hlo, hhi⟩ := gap x hpos
  let g : ℝ := 2^(C*3^logStar x)
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨n,hH,hlo,(sub_le_iff_le_add'.mpr hhi).trans ?_⟩
  calc
    g = g^(1:ℝ) := (Real.rpow_one g).symm
    _ ≤ g^((k:ℝ)*ε) := Real.rpow_le_rpow_of_exponent_le hg hkε
    _ = (g^k)^ε := Real.rpow_natCast_mul (zero_le_one.trans hg) k ε
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hg) _) hx hε.le

end ButsonTowers.ShortIntervalBound
