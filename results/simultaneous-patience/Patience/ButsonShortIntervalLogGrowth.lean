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
public import Patience.ButsonShortIntervalBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ButsonTowers.ShortIntervalBound
open Filter
open scoped Topology

theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_two_pow_self (n:=tower i)

theorem logStar_le_of_le_tower {x : ℝ} {i : ℕ} (h : x ≤ tower i) : logStar x ≤ i :=
  Nat.find_min' _ h

theorem logStar_tendsto : Tendsto logStar atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (tower b : ℝ)] with x hx
  by_contra! h
  have up : (tower (logStar x) : ℝ) ≤ tower b := by
    exact_mod_cast tower_strictMono.monotone h.le
  linarith [le_tower_logStar x]

private theorem six_mul_le_two_pow {n : ℕ} (hn : 6 ≤ n) : 6*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem six_pow_le_tower {i : ℕ} (hi : 3 ≤ i) : 6^i ≤ tower i := by
  induction i, hi using Nat.le_induction with
  | base => decide +kernel
  | succ i hi ih =>
    have h₀ : 6 ≤ tower i := (by decide +kernel : 6 ≤ tower 3).trans (tower_strictMono.monotone hi)
    change 6^(i+1) ≤ 2^(tower i)
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 6 ih).trans (six_mul_le_two_pow h₀)

private theorem width_le_tower (L j : ℕ) (hL : L ≤ j) (hj : 3 ≤ j) : L*3^j ≤ tower j := by
  have le : L ≤ 2^j := le_trans hL (Nat.lt_two_pow_self (n:=j)).le
  calc
    L*3^j ≤ 2^j * 3^j := Nat.mul_le_mul_right _ le
    _ = 6^j := (Nat.mul_pow 2 3 j).symm
    _ ≤ tower j := six_pow_le_tower hj

/-- The r-th binary logarithm takes a number above a tower level to a
number above the level r steps below it. -/
private theorem tower_under_logs (r j : ℕ) (x : ℝ) (hx : (tower (j+r) : ℝ) ≤ x) :
    (tower j : ℝ) ≤ (Real.logb 2)^[r] x := by
  induction r generalizing x with
  | zero => simpa using hx
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    have hlo : 0 < (tower (j+(r+1)) : ℝ) := by
      exact_mod_cast (show 0 < tower (j+(r+1)) by have := level_le (j+(r+1)); omega)
    have hh := (Real.strictMonoOn_logb (b:=(2:ℝ)) (by norm_num)).monotoneOn
      (show _ ∈ Set.Ioi 0 from hlo) (show x ∈ Set.Ioi 0 from hlo.trans_le hx) hx
    rw [Nat.add_succ, tower, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hh
    exact hh

/-- Every fixed power of the gap bound is eventually smaller than any
prescribed iterate of the binary logarithm. -/
theorem eventually_gap_pow_le_iterated_log (C k r : ℕ) :
    ∀ᶠ x : ℝ in atTop, ((2:ℝ)^(C*3^logStar x))^k ≤ (Real.logb 2)^[r] x := by
  let L := k*C*3^(r+2)
  filter_upwards [logStar_tendsto.eventually_ge_atTop (L+r+5)] with x hx
  let j := logStar x - (r+2)
  have he : logStar x = j+(r+2) := by dsimp [j]; omega
  have hL : L ≤ j := by dsimp [j]; omega
  have h₃ : 3 ≤ j := by dsimp [j]; omega
  have hprev : (tower (j+1+r) : ℝ) ≤ x := by
    by_contra! h
    have := logStar_le_of_le_tower h.le
    omega
  have natBound : (C*3^logStar x)*k ≤ tower j := by
    rw [he, pow_add]
    calc
      C * (3^j * 3^(r+2)) * k = L * 3^j := by dsimp [L]; ring
      _ ≤ tower j := width_le_tower L j hL h₃
  calc
    ((2:ℝ)^(C*3^logStar x))^k = 2^((C*3^logStar x)*k) := (pow_mul ..).symm
    _ ≤ (tower (j+1) : ℝ) := by
      rw [tower, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) natBound
    _ ≤ _ := tower_under_logs r (j+1) x hprev

theorem eventually_gap_sq_le (C : ℕ) :
    ∀ᶠ x : ℝ in atTop, ((2:ℝ)^(C*3^logStar x))^2 ≤ x := by
  simpa using eventually_gap_pow_le_iterated_log C 2 0

end ButsonTowers.ShortIntervalBound
