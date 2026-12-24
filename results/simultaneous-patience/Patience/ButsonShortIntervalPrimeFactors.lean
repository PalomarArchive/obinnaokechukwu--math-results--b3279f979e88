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
public import Patience.ButsonShortIntervalSmooth
public import Mathlib.Data.Nat.Factors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace ButsonTowers.ShortIntervalLengths

/-- Positive smooth integers in the ordinary prime-divisor formulation. -/
def SmoothPositive (bound a : ℕ) : Prop :=
  0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ bound

/-- The k=1, s=3 smooth-summand input, with a fixed power of the binary
digit length as the smoothness bound. -/
def ThreePrimeSmooth (κ n₀ : ℕ) : Prop := ∀ n, n₀ ≤ n →
  ∃ a b c : ℕ, a+b+c=n ∧
    ∀ u ∈ [a,b,c], SmoothPositive ((n.log2+1)^κ) u

/-- The usual natural-logarithm form of the existence consequence of
Drappeau and Shao, Theorem 2.4 (k=1 and s=3). -/
def ThreeLogSmooth (κ n₀ : ℕ) : Prop := ∀ n, n₀ ≤ n →
  ∃ a b c : ℕ, a+b+c=n ∧ ∀ u ∈ [a,b,c], 0<u ∧
    ∀ p : ℕ, p.Prime → p ∣ u → (p:ℝ) ≤ (Real.log n)^κ

theorem primeSmooth_of_logSmooth {κ n₀ : ℕ} (h : ThreeLogSmooth κ n₀) :
    ThreePrimeSmooth κ n₀ := by
  intro n hn
  obtain ⟨a,b,c,total,smooth⟩ := h n hn
  have ha := (smooth a (by simp)).1
  have np : 0<n := by omega
  have logBound : Real.log n ≤ (n.log2+1:ℕ) := by
    have nb : n < 2^(n.log2+1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) n
    have nr : (n:ℝ) ≤ (2:ℝ)^(n.log2+1) := by exact_mod_cast nb.le
    have log2 : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have lt := Real.log_le_log (by exact_mod_cast np) nr
    rw [Real.log_pow] at lt
    have nonneg : (0:ℝ) ≤ (n.log2+1:ℕ) := by positivity
    exact lt.trans (by simpa using mul_le_mul_of_nonneg_left log2 nonneg)
  refine ⟨a,b,c,total,?_⟩
  intro u hu
  obtain ⟨up,cap⟩ := smooth u hu
  refine ⟨up,?_⟩
  intro p hp hd
  have low : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast np)
  exact_mod_cast (cap p hp hd).trans (pow_le_pow_left₀ low logBound κ)

theorem threeSmooth_of_primeSmooth {κ n₀ : ℕ} (h : ThreePrimeSmooth κ n₀) :
    ThreeSmooth κ n₀ := by
  intro n hn
  obtain ⟨a,b,c,total,smooth⟩ := h n hn
  have ha := smooth a (by simp)
  have hb := smooth b (by simp)
  have hc := smooth c (by simp)
  refine ⟨a.primeFactorsList,b.primeFactorsList,c.primeFactorsList,?_,?_⟩
  · simpa only [Nat.prod_primeFactorsList ha.1.ne', Nat.prod_primeFactorsList hb.1.ne',
      Nat.prod_primeFactorsList hc.1.ne'] using total
  · have bound {u : ℕ} (hu : SmoothPositive ((n.log2+1)^κ) u) {p : ℕ}
        (hp : p ∈ u.primeFactorsList) : 0<p ∧ p≤(n.log2+1)^κ :=
      ⟨Nat.pos_of_mem_primeFactorsList hp,
       hu.2 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)⟩
    intro l hl p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact bound ha hp
    · exact bound hb hp
    · exact bound hc hp

end ButsonTowers.ShortIntervalLengths
