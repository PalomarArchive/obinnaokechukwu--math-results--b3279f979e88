module
public import Patience.ProfileLogs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Per-block logarithmic gain of the actual integer amplifier -/
@[expose] public section
namespace Patience.Profile
open Real
noncomputable section

private theorem exponent_count {r : ℕ} (hr : 4≤r) :
    (r*(r-1)-1)+(2*r+1)=r*(r+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 4+k-1=3+k by omega]
  have hp : 1 ≤ (4+k)*(3+k) := Nat.mul_pos (by omega) (by omega)
  have hh := Nat.sub_add_cancel hp
  have he : (4+k)*(3+k)+2*(4+k)=(4+k)*(4+k+1) := by ring
  omega

/-- Pair the two endpoint losses per side length with K≤r; the residual
loss from rounding the block radius is at most log(5K)/2 per coordinate. -/
theorem block_log_gain {N q : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ} (hC : 0≤C)
    (hpoly : (q:ℝ)≤(N:ℝ)^C) {M : ℝ}
    (hM : ((q:ℝ)*blockSide N/2)^(blockSide N*(blockSide N-1)-1)/(blockSide N:ℝ)≤M) :
    (blockSize N:ℝ)*scaleLog q N - (blockSize N:ℝ)*(3*C+12)*log (log (N:ℝ)) ≤ log M := by
  let r := blockSide N
  let u := blockSize N
  let K := widthLog N
  let e := r*(r-1)-1
  let a := scaleLog q N
  let v := log ((q:ℝ)*r/2)
  let z := log (log (N:ℝ))
  obtain ⟨hr,_,hKr,_,_⟩ := block_selection N hn
  change 4≤r at hr
  have hrp : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have hnp : (0:ℝ)<N := by exact_mod_cast ((by decide : 0<2^128).trans_le hn)
  have hqp : (0:ℝ)<q := by exact_mod_cast hq
  have basep : (0:ℝ)<q*r/2 := by positivity
  change ((q:ℝ)*r/2)^e/(r:ℝ)≤M at hM
  have hlog := log_le_log (div_pos (pow_pos basep _) hrp) hM
  rw [log_div (pow_pos basep _).ne' hrp.ne',log_pow] at hlog
  change (e:ℝ)*v-log (r:ℝ)≤log M at hlog
  obtain ⟨hz,_,_,h5,_⟩ := length_control N hn
  change 1≤z at hz
  have ha : a ≤ (C+1)*(K:ℝ) := (scale_control hn hq C hC hpoly).2
  have hdiff : a-v≤15*z/2 := by
    have hx := density_log_loss N hn
    dsimp only [a,scaleLog,v,r]
    rw [log_div (mul_pos hqp (sqrt_pos.mpr hnp)).ne' (by norm_num),
      log_div (mul_pos hqp hrp).ne' (by norm_num),log_mul hqp.ne' (sqrt_pos.mpr hnp).ne',
      log_mul hqp.ne' hrp.ne',log_sqrt hnp.le]
    linarith
  have hu : (u:ℝ)=(r:ℝ)*(r+1) := by dsimp only [u,r,blockSize]; push_cast; rfl
  have heq : (e:ℝ)+(2*(r:ℝ)+1)=(u:ℝ) := by exact_mod_cast exponent_count hr
  have hKr' : (K:ℝ)≤r := by exact_mod_cast hKr
  have hd : (2*(r:ℝ)+1)*a ≤ 3*(u:ℝ)*(C+1) := by
    have hx := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ)≤2*r+1)
    have hy : (2*(r:ℝ)+1)*K ≤ 3*(u:ℝ) := by
      rw [hu]; nlinarith [mul_le_mul_of_nonneg_left hKr' (by positivity : (0:ℝ)≤2*r+1)]
    nlinarith only [hx,mul_le_mul_of_nonneg_right hy (by linarith : 0≤C+1)]
  have hel : (e:ℝ)≤u := by linarith
  have hlogr : log (r:ℝ) ≤ u := by rw [hu]; nlinarith [log_le_sub_one_of_pos hrp]
  have h1 := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (α:=ℝ) e)
  have h2 := mul_le_mul_of_nonneg_right hel (by linarith : 0≤15*z/2)
  have h3 : 3*(u:ℝ)*(C+1)+(u:ℝ)+(u:ℝ)*(15*z/2) ≤ (u:ℝ)*(3*C+12)*z := by
    apply le_trans (le_of_eq (by ring : _=(u:ℝ)*(3*(C+1)+1+15*z/2))) _
    rw [mul_assoc (u:ℝ) (3*C+12) z]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hz)]
  change (u:ℝ)*a-(u:ℝ)*(3*C+12)*z≤log M
  nlinarith only [hlog,h1,h2,h3,hd,hlogr,congrArg (fun t : ℝ => t*a) heq]

end
end Patience.Profile
