module
public import Patience.ProfilePacking
public import Patience.OrdersGreedyDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Binary length, physical block radius and logarithmic losses -/
@[expose] public section
namespace Patience.Profile
open Real
noncomputable section

def scaleLog (q N : ℕ) := log ((q:ℝ)*sqrt N/2)

theorem length_control (N : ℕ) (hn : 2^128≤N) :
    1 ≤ log (log (N:ℝ)) ∧ log (N:ℝ) ≤ widthLog N ∧
    (widthLog N:ℝ) ≤ 3*log (N:ℝ) ∧ log (5*(widthLog N:ℝ)) ≤ 15*log (log (N:ℝ)) ∧
    (widthLog N:ℝ)^2 ≤ N := by
  have h2 : (1/2:ℝ) ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); linarith
  have hNP : 0<N := lt_of_lt_of_le (by decide : 0<2^128) hn
  have h : (2:ℝ)^128 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl := log_le_log (by positivity : 0<(2:ℝ)^128) h
  rw [log_pow] at hl; norm_num at hl
  have hLN : 4 ≤ log (N:ℝ) := by linarith
  have hll : 1 ≤ log (log (N:ℝ)) := by
    have hx := log_le_log (by norm_num : 0<(2:ℝ)^2) (by norm_num; linarith : (2:ℝ)^2 ≤ log N)
    rw [log_pow] at hx; norm_num at hx; linarith
  have hpow : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hNP.ne'
  have hs := log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 N)) hpow
  rw [log_pow] at hs
  have hk : (widthLog N:ℝ) ≤ 3*log N := by
    dsimp [widthLog]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.log 2 N) : (0:ℝ)≤_) (sub_nonneg.mpr h2)]
  have hKpos : 0<(widthLog N:ℝ) := by exact_mod_cast Nat.succ_pos _
  have hc := log_le_log (by positivity : 0<5*(widthLog N:ℝ))
    (by linarith : 5*(widthLog N:ℝ)≤15*log N)
  rw [log_mul (by norm_num) (by linarith : log (N:ℝ) ≠ 0)] at hc
  have hg := (large_guard N hn).2
  have hK : widthLog N ≤ guard N := by dsimp [widthLog,guard]; omega
  have hk4 : widthLog N^4≤N := (Nat.pow_le_pow_left hK 4).trans hg
  have hk2 : widthLog N^2≤N :=
    (Nat.pow_le_pow_right (by dsimp [widthLog]; omega : 0<widthLog N) (by decide : 2≤4)).trans hk4
  exact ⟨hll,Orders.real_log_le_length hNP,hk,
    by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15)], by exact_mod_cast hk2⟩

theorem scale_control {q N : ℕ} (hn : 2^128≤N) (hq : 0<q) (C : ℝ) (hC : 0≤C)
    (hqp : (q:ℝ)≤(N:ℝ)^C) :
    0 ≤ scaleLog q N ∧ scaleLog q N ≤ (C+1)*(widthLog N:ℝ) := by
  have hN : 4 ≤ N := (by decide : 4≤2^128).trans hn
  have hNp : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hL := length_control N hn
  have hpow := log_le_log (by positivity : (0:ℝ)<q) hqp
  rw [log_rpow hNp] at hpow
  have hs : 2≤sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
  have hK : 0≤(widthLog N:ℝ) := Nat.cast_nonneg _
  unfold scaleLog
  constructor
  · apply log_nonneg; nlinarith [mul_le_mul_of_nonneg_right hq1 (sqrt_nonneg (N:ℝ))]
  · rw [log_div (by positivity) (by norm_num),log_mul (by positivity) (by positivity),log_sqrt hNp.le]
    nlinarith [mul_le_mul_of_nonneg_left hL.2.1 hC,log_nonneg (by norm_num : (1:ℝ)≤2)]

theorem density_log_loss (N : ℕ) (hn : 2^128≤N) :
    log (N:ℝ)/2-log (blockSide N:ℝ) ≤ log (5*(widthLog N:ℝ))/2 := by
  obtain ⟨hr,_,_,_,hs⟩ := block_selection N hn
  have hrp : 0<(blockSide N:ℝ) := by exact_mod_cast (by omega : 0<blockSide N)
  have hkp : 0<(widthLog N:ℝ) := by exact_mod_cast Nat.succ_pos _
  have hb : (N:ℝ) ≤ (5*(widthLog N:ℝ))*(blockSide N:ℝ)^2 := by
    have hx : (N:ℝ)≤5*(blockSide N:ℝ)^2*(widthLog N:ℝ) := by exact_mod_cast hs
    linarith
  have hh := log_le_log (by exact_mod_cast (by omega : 0<N) : (0:ℝ)<N) hb
  rw [log_mul (by positivity) (by positivity),log_pow] at hh; norm_num at hh; linarith
end
end Patience.Profile
