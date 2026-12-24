module
public import Patience.SharpInputs
/-! # Scalar estimates at two nearby effective dimensions -/
@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

theorem phi_increment {q h d N : ℕ} {C : ℝ} (hn : 2≤N) (hC : 0≤C) (hh : 0<h)
    (hhd : h≤d) (hd : d≤N) (hq : 0<q) (hp : (q:ℝ)≤(N:ℝ)^C) :
    Upper.phi q d-Upper.phi q h ≤ ((d-h:ℕ):ℝ)*((C+1)*log (2*(N:ℝ))+1) := by
  have hh0 : (0:ℝ)<h := by exact_mod_cast hh
  have hd0 : (0:ℝ)<d := by exact_mod_cast hh.trans_le hhd
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have he : (h:ℝ)≤d := by exact_mod_cast hhd
  have H := log_le_sub_one_of_pos (div_pos hd0 hh0)
  rw [log_div hd0.ne' hh0.ne'] at H
  have hH := mul_le_mul_of_nonneg_left H hh0.le
  have hx : (h:ℝ)*((d:ℝ)/h-1)=(d:ℝ)-h := by field_simp
  rw [hx] at hH
  have hlog (x : ℕ) (hx : 0<(x:ℝ)) : log ((q:ℝ)*sqrt x/2)=log q+log (x:ℝ)/2-log 2 := by
    rw [log_div (by positivity) (by norm_num),log_mul hq0.ne' (sqrt_pos.mpr hx).ne',log_sqrt hx.le]
  have hb := TourLimit.log_base_le hn hd hq hC hp
  rw [hlog d hd0] at hb
  unfold Upper.phi
  rw [hlog d hd0,hlog h hh0,Nat.cast_sub hhd]
  nlinarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he),hH,he]

theorem denominator_loss {a N : ℕ} (ha : a≤N) (hN : 2≤N) :
    log (16*(a:ℝ)^2+1)≤ 20*log (2*(N:ℝ)) := by
  have h2 : (2:ℝ)≤N := by exact_mod_cast hN
  have h0 : 0<(N:ℝ) := by linarith
  have ha' : (a:ℝ)≤N := by exact_mod_cast ha
  have hb : 16*(a:ℝ)^2+1≤(N:ℝ)^2*17 := by
    nlinarith [sq_le_sq' (by linarith [Nat.cast_nonneg (α:=ℝ) a] : -(N:ℝ)≤a) ha']
  have hx := log_le_log (by positivity : (0:ℝ)<16*(a:ℝ)^2+1) hb
  rw [log_mul (x:=(N:ℝ)^2) (y:=17) (by positivity) (by norm_num),log_pow] at hx
  norm_num at hx
  have hL : 1≤log (2*(N:ℝ)) := by
    have hlog := log_le_log (by norm_num : (0:ℝ)<2^2) (by nlinarith : (2:ℝ)^2≤2*N)
    rw [log_pow] at hlog; norm_num at hlog
    have hg := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hg
    linarith
  have hLN := log_le_log h0 (by linarith : (N:ℝ)≤2*N)
  linarith only [hL,hLN,hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)]
end
end Patience.Sharp
