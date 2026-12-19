module

public import AdderBounds.Table108
public import AdderBounds.Regular
public import AdderBounds.LogCertificate
public import AdderBounds.QCertificate
public import AdderBounds.Capacity

@[expose] public section

/-! # Strict arithmetic for the 34,668-bit construction
Keep incidence growth symbolic. Only the integer witness and a lower bound on Q require large computations.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique

open Config

private lemma q_test {a b v u d ν : ℕ} (h : a ≤ b) (hb : 0 < b) (hv : 0 < v)
    (hc : u * (b^d * 2^(ν*d)) ≤ num d a b ν (d+1) * v) :
    (u:ℝ)/v ≤ Q d ((a:ℝ)/b) ν := by
  rw [q_ratio d ν h hb, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

set_option maxRecDepth 8192 in
theorem retained : (820641527:ℝ)/10000000000 ≤ Q 107 (7/8) 1 := by
  simpa only [Nat.cast_ofNat] using q_test (u:=820641527) (v:=10000000000)
    (a:=7) (b:=8) (d:=107) (ν:=1) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma arithmetic (x y : ℝ) (hx : 0<x)
    (h : (finalValue:ℝ) ≤ 5^108*x)
    (hr : (820641527:ℝ)/10000000000 ≤ y) :
    1.3201740*34668 < 5778*Real.logb 2 240 + (Real.logb 2 x + 108*Real.logb 2 y) := by
  have ht : (0:ℝ) < finalValue := Nat.cast_pos.mpr (by decide +kernel)
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ht h
  rw [Real.logb_mul (by positivity) hx.ne',Real.logb_pow] at h₁
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) hr
  have a := lower_bit (u:=240) (e:=7) (r:=906890595294412) (by decide)
    (by unfold cert; decide +kernel)
  have b := lower_bit (u:=finalValue) (e:=722) (r:=115482835898584) (by decide +kernel)
    (by unfold cert; decide +kernel)
  have c := upper_bit (u:=5) (e:=3) (r:=678071904877798) (by decide) (by decide)
    (by unfold cert; decide +kernel)
  have d := lower_frac (u:=820641527) (v:=10000000000) (e:=4) (r:=392895970999031)
    (by decide) (by decide) (by unfold cert; decide +kernel)
  simp only [bit,scale,Nat.cast_ofNat] at a b c d h₁
  linarith only [a,b,c,d,h₁,h₂]

theorem short_rate {A : Books 2 34668} (ha : ZeroError A) {V : Type}
    [LinearOrder V] [Fintype V] (h : Fintype.card V=108)
    (hc : 240^5778 * (growth (arrow (V:=V)) (1/5) * Q 107 (7/8) 1 ^ 108) ≤
      (Fintype.card (Message A):ℝ)) : 1.3201740 < rate A := by
  have hp := growth_pos (arrow (V:=V)) (by norm_num : (0:ℝ)<=(1/5))
  have hq := Q_pos 107 1 (by norm_num : (0:ℝ)<7/8) (by norm_num)
  rw [rate_eq_log_card ha,Nat.cast_ofNat,lt_div_iff₀ (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.logb_le_logb_of_le (by norm_num) (by positivity) hc)
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul hp.ne' (by positivity),
      Real.logb_pow,Real.logb_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact arithmetic _ _ hp (count108 h) retained

end AdderBounds.Graph.Clique
