module

public import AdderBounds.Gain
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Integer certificates for Bernoulli retention
Multiply every term by b^d · 2^(νd); the integer recurrence is used
only after proving equality with the real expression Q.
-/
noncomputable section
namespace AdderBounds.Graph.Config
def term (d a b ν i : ℕ) :=
  Nat.fast_choose d i * a^i * (b-a)^(d-i) *
    Nat.fast_choose (ν*i) (ν*i/2) * 2^(ν*d-ν*i)
def num (d a b ν : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => num d a b ν i + term d a b ν i

open Finset
private lemma num_sum (d a b ν m : ℕ) :
    num d a b ν m = ∑ i ∈ range m, term d a b ν i := by
  induction m with
  | zero => simp [num]
  | succ i ih => rw [num,ih,sum_range_succ]

private lemma term_eq {a b d i : ℕ} (ν : ℕ) (h : a ≤ b) (hb : 0 < b) (hi : i ≤ d) :
    (term d a b ν i : ℝ) / ((b:ℝ)^d * 2^(ν*d)) =
      (d.choose i : ℝ) * ((a:ℝ)/b)^i * (1-(a:ℝ)/b)^(d-i) * central (ν*i) := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hc : (b:ℝ)^d = (b:ℝ)^i * (b:ℝ)^(d-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have ht : (2:ℝ)^(ν*d) = 2^(ν*i) * 2^(ν*d-ν*i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.mul_le_mul_left ν hi)]
  rw [term, ← Nat.choose_eq_fast_choose, central, binMass, show 1-(a:ℝ)/b = (b-a)/b by
    rw [sub_div, div_self hb'.ne'], div_pow, div_pow, hc,ht]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub h]
  field_simp

theorem q_ratio {a b : ℕ} (d ν : ℕ) (h : a ≤ b) (hb : 0 < b) :
    Q d ((a:ℝ)/b) ν = (num d a b ν (d+1) : ℝ) / ((b:ℝ)^d * 2^(ν*d)) := by
  rw [Q, num_sum, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun i hi => (term_eq ν h hb (Nat.le_of_lt_succ (mem_range.mp hi))).symm

private lemma q_test {a b v u d ν : ℕ} (h : a ≤ b) (hb : 0 < b) (hv : 0 < v)
    (hc : u * (b^d * 2^(ν*d)) ≤ num d a b ν (d+1) * v) :
    (u:ℝ)/v ≤ Q d ((a:ℝ)/b) ν := by
  rw [q_ratio d ν h hb, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

set_option maxRecDepth 8192 in
theorem q_two : (8939880703480 : ℝ) / 100000000000000 ≤ Q 90 (7/8) 1 := by
  simpa only [Nat.cast_ofNat] using q_test (u:=8939880703480) (v:=100000000000000)
    (a:=7) (b:=8) (d:=90) (ν:=1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem q_three : (9836455407733 : ℝ) / 100000000000000 ≤ Q 41 (4/5) 2 := by
  simpa only [Nat.cast_ofNat] using q_test (u:=9836455407733) (v:=100000000000000)
    (a:=4) (b:=5) (d:=41) (ν:=2) (by decide) (by decide) (by decide) (by decide +kernel)

end AdderBounds.Graph.Config
