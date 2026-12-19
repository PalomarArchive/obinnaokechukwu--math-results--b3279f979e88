module

public import AdderBounds.Factors
public import AdderBounds.Series
public import AdderBounds.QCertificate

@[expose] public section

/-! # Two-sided integer certificates for the logarithms in Table 3
Scale each ratio into [1,2] and bound both natural logs before dividing.
-/
noncomputable section
open Real
namespace AdderBounds.Graph.Config
theorem tight (u v a b c l r : ℕ)
    (hv : 0<v) (h : v*2^b ≤ u*2^a) (h' : u*2^a ≤ 2*(v*2^b))
    (hc : Precise.floorSum (u*2^a) (v*2^b) 21 = c)
    (hl : l*69314718055994530956 ≤ c*1000000000000000)
    (hr : (c+22)*1000000000000000 ≤ r*69314718055994530934) :
    (l:ℝ)/1000000000000000 - a+b ≤ logb 2 ((u:ℝ)/v) ∧
    logb 2 ((u:ℝ)/v) ≤ (r:ℝ)/1000000000000000 - a+b := by
  have hu : 0<u := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h)
  have two := Precise.series (u:=2) (v:=1) (b:=69314718055994530934)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have value := Precise.series (by positivity) h h' hc
  norm_num only [Precise.scale,Nat.cast_ofNat,Nat.cast_one,div_one] at two value
  have lo : (l:ℝ)*69314718055994530956 ≤ c*1000000000000000 := by exact_mod_cast hl
  have hi : ((c:ℝ)+22)*1000000000000000 ≤ r*69314718055994530934 := by exact_mod_cast hr
  let y := ((u*2^a:ℕ):ℝ)/((v*2^b:ℕ):ℝ)
  have hy : logb 2 y = logb 2 ((u:ℝ)/v)+a-b := by
    have hb : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
    unfold y
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [logb_div (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_div (by positivity) (by positivity),
      logb_pow,logb_pow,hb]
    ring
  have hz : 0 < log 2 := log_pos (by norm_num)
  have l' : (l:ℝ)/1000000000000000 ≤ logb 2 y := by
    rw [logb,div_le_div_iff₀ (by norm_num) hz]
    linarith only [lo,mul_le_mul_of_nonneg_left two.2 (Nat.cast_nonneg (α:=ℝ) l),value.1]
  have r' : logb 2 y ≤ (r:ℝ)/1000000000000000 := by
    rw [logb,div_le_div_iff₀ hz (by norm_num)]
    linarith only [hi,mul_le_mul_of_nonneg_left two.1 (Nat.cast_nonneg (α:=ℝ) r),value.2]
  constructor <;> linarith only [l',r',hy]

theorem Q_literal (d a b ν u v : ℕ) (ha : a ≤ b) (hb : 0<b)
    (hu : num d a b ν (d+1) = u) (hv : b^d * 2^(ν*d) = v) :
    Q d ((a:ℝ)/b) ν = (u:ℝ)/v := by
  rw [q_ratio d ν ha hb,hu,←hv]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
end AdderBounds.Graph.Config
