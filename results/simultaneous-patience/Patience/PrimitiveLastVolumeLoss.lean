module
public import Patience.PrimitiveLastVolumeStream
public import Patience.UpperLog

/-! # Explicit log-volume loss in the last columns -/
open Real Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive

/-- The first-block loss and the actual per-column factor give a nonzero
physical determinant and an explicit finite log loss. -/
public theorem last_volume_loss {h s t q r : ℕ} (hh : 0<h) (he : s+t=h)
    (Z z : ℝ) (hz : z≠0) (hl : s*log (q*√h/2)-20*r ≤ log |z|)
    (hv : |z| * (1/(3*(h:ℝ)))^t ≤ |Z|) :
    Z≠0 ∧ Upper.phi q h-(20*r+(t:ℝ)*(log (3*(h:ℝ))+log (q*√h/2))) ≤ log |Z| := by
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have hp : 0 < |z| * (1/(3*(h:ℝ)))^t := mul_pos (abs_pos.mpr hz) (by positivity)
  have hlog := log_le_log hp hv
  rw [log_mul (abs_ne_zero.mpr hz) (by positivity),log_pow,one_div,log_inv] at hlog
  have hs : (s:ℝ)+t=h := by exact_mod_cast he
  refine ⟨abs_pos.mp (hp.trans_le hv),?_⟩
  unfold Upper.phi
  nlinarith only [hl,hlog,congrArg (· * log (q*√h/2)) hs]

/-- For logarithmic row/column budgets this is exactly the required
two-logarithm loss; the constants do not depend on h or q. -/
public theorem last_volume_loss_uniform {h q r t : ℕ} (hh : 0<h) (hq : 0<q)
    {A B : ℝ} (ha : 0≤A) (hr : (r:ℝ)≤A*log (2*(h:ℝ)))
    (ht : (t:ℝ)≤B*log (2*(h:ℝ))) :
    20*r+(t:ℝ)*(log (3*(h:ℝ))+log (q*√h/2)) ≤
      (20*A/log 2+3*B)*log (2*(h:ℝ))*log (2*(h:ℝ)*q) := by
  have hh' : (1:ℝ)≤h := by exact_mod_cast hh
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hp : 0<(h:ℝ) := by positivity
  have hqp : 0<(q:ℝ) := by positivity
  let m := 2*(h:ℝ)*q
  have hm : 2≤m := by dsimp [m]; nlinarith [mul_le_mul hh' hq' (by norm_num) (by positivity)]
  have hm' : 2*(h:ℝ)≤m := by dsimp [m]; nlinarith [mul_le_mul_of_nonneg_left hq' hp.le]
  have hmpos : 0<m := by linarith
  have hl2 : 0<log 2 := log_pos (by norm_num)
  have hlm : log 2≤log m := log_le_log (by norm_num) hm
  have hlg : 0≤log m := hl2.le.trans hlm
  have hhlog : 0≤log (2*(h:ℝ)) := log_nonneg (by linarith)
  have hsqrt : √(h:ℝ)≤h := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (h:ℝ),sq_nonneg (√(h:ℝ)-1)]
  have h1 : log (3*(h:ℝ))≤2*log m := by
    rw [←show log (m^2)=2*log m by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hm hmpos.le]
  have h2 : log (q*√h/2)≤log m := log_le_log (by positivity) (by
    dsimp [m]; nlinarith [mul_le_mul_of_nonneg_left hsqrt hqp.le,mul_nonneg hqp.le hp.le])
  have hb' : (t:ℝ)*(log (3*(h:ℝ))+log (q*√h/2)) ≤ (B*log (2*(h:ℝ)))*(3*log m) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h1,h2]) (Nat.cast_nonneg t)).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
  have hpre : ((20*A/log 2)*log (2*(h:ℝ)))*log 2=20*(A*log (2*(h:ℝ))) := by
    field_simp
  have har : 20*(r:ℝ) ≤ ((20*A/log 2)*log (2*(h:ℝ)))*log m := calc
    _ ≤ 20*(A*log (2*(h:ℝ))) := by linarith
    _ = _ := hpre.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlm (by positivity)
  change _ ≤ (20*A/log 2+3*B)*log (2*(h:ℝ))*log m
  linarith only [har,hb']
end Patience.Primitive
