module
public import Patience.ProfileLogs
public import Patience.EqualizerProfileGame
/-! # The denominator for the conversion costs only a linear logarithmic error -/
@[expose] public section
namespace Patience.Profile
open Real
noncomputable section

set_option maxRecDepth 15000 in
theorem factor_control (N : ℕ) (hn : 2^128≤N) :
    0<Conversion.bandFactor (room N) (guard N) ∧
    log (Conversion.bandFactor (room N) (guard N))≤40*N := by
  let h := guard N
  let m := room N
  let T : ℝ := DigitChain.target (3*h)
  have hN : 1≤N := (by decide : 1≤2^128).trans hn
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hguard : h≤N := by
    have hh : 0<h := by dsimp [h,guard]; omega
    have he : h≤h^4 := by simpa using Nat.pow_le_pow_right hh (by decide : 1≤4)
    exact he.trans (large_guard N hn).2
  have hm : 0<m := by
    obtain ⟨ht,hu,hs,_,_⟩ := pack N hn
    have hu' : 0<blockSize N := by omega
    have htu := Nat.mul_pos ht hu'
    dsimp [m,room]; omega
  have hmN : m≤N := Nat.sub_le _ _
  have hmp : (0:ℝ)<m := by exact_mod_cast hm
  have hmr : (m:ℝ)≤N := by exact_mod_cast hmN
  have hT : 1≤T := by
    have hq := DigitChain.target_pos (3*h)
    dsimp [T]; exact_mod_cast (by omega : (1:ℤ)≤DigitChain.target (3*h))
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hTpow : T≤(4:ℝ)^(3*h+2) := by
    have hx := DigitChain.digitWeight_exact (3*h)
    have hz : DigitChain.target (3*h)≤(4:ℤ)^(3*h+1+1) := by
      rw [DigitChain.target,pow_succ]; linarith [Int.natCast_nonneg (DigitChain.digitWeight (3*h))]
    dsimp only [T]; exact_mod_cast hz
  have htLog := log_le_log hTp hTpow
  rw [log_pow] at htLog
  have hg : (h:ℝ)≤N := by exact_mod_cast hguard
  have hTlog : log T ≤ (3*(N:ℝ)+2)*3 := by
    push_cast at htLog
    have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    nlinarith only [htLog,hg,mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ)≤3*(h:ℝ)+2)]
  change 0 < (m:ℝ)*(T+16*(m:ℝ)^2+1) ∧ log ((m:ℝ)*(T+16*(m:ℝ)^2+1))≤40*N
  have hPos : 0 < (m:ℝ)*(T+16*(m:ℝ)^2+1) := by positivity
  have hNs : (1:ℝ)≤(N:ℝ)^2 := one_le_pow₀ hNr
  have hNsT : (N:ℝ)^2 ≤ (N:ℝ)^2*T := by simpa using mul_le_mul_of_nonneg_left hT (sq_nonneg (N:ℝ))
  have hTNs : T ≤ (N:ℝ)^2*T := by simpa using mul_le_mul_of_nonneg_right hNs hTp.le
  have hbound : (m:ℝ)*(T+16*(m:ℝ)^2+1) ≤ (N:ℝ)^3*T*18 := by
    have h1 : T+16*(m:ℝ)^2+1≤(N:ℝ)^2*T*18 := by
      nlinarith only [sq_le_sq' (by linarith : -(N:ℝ)≤m) hmr,hNsT,hTNs,hNs]
    calc _ ≤ (N:ℝ)*((N:ℝ)^2*T*18) := mul_le_mul hmr h1 (by positivity) (by positivity)
         _ = _ := by ring
  have hz := log_le_log hPos hbound
  rw [log_mul (x := (N:ℝ)^3*T) (y := (18:ℝ)) (by positivity) (by norm_num),
    log_mul (x := (N:ℝ)^3) (y:=T) (by positivity) hTp.ne',log_pow] at hz
  norm_num at hz
  have hnp : (0:ℝ)<N := zero_lt_one.trans_le hNr
  exact ⟨hPos,by linarith only [hz,hTlog,hNr,log_le_sub_one_of_pos hnp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)]⟩
end
end Patience.Profile
