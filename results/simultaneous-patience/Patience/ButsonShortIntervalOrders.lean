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
public import Patience.ButsonShortIntervalInsertion
public import Patience.ButsonShortIntervalPrimeFactors

@[expose] public section

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths

/-- All four packet rules are constructions. The single external premise
states that sufficiently large integers have three positive smooth summands. -/
theorem uniform_dyadic_orders_of_three_smooth_summands
    {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) : UniformDyadicOrders :=
  dyadic_orders_from_smooth packetAt_product packetAt_insert
    (threeSmooth_of_primeSmooth (primeSmooth_of_logSmooth smooth))

/-- The short interval contains an actual real Hadamard order. -/
theorem hadamard_orders_in_short_intervals {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) :=
  (uniform_dyadic_orders_of_three_smooth_summands smooth).shortInterval

/-- For any prescribed positive q, the stated exponent suffices for every
higher power of two multiplying q. -/
theorem dyadic_multiples_of_prescribed_order {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ q : ℕ, 0<q → ∀ e : ℕ, C*3^logStar (q:ℝ) ≤ e →
      HadamardExists (2^e*q) :=
  (uniform_dyadic_orders_of_three_smooth_summands smooth).prescribed

end ButsonTowers.ShortIntervalBound
