module
public import Patience.TourLimitEstimate
public import Patience.UpperLog
/-! # Scalar estimates for the prescribed-rank logarithmic law -/
open Filter Real
open scoped Topology
namespace Patience.TourLimit
noncomputable section

/-- The loss in the logarithm of the tour witness is controlled by the
missing order and a single logarithm of the payoff base. -/
public theorem finite_log_loss {d r q : ℕ} {Z M : ℝ} (hr : 4≤r) (hq : 0<q)
    (hrx : (r:ℝ) ≤ √(d:ℝ)) (hM : 1≤M) (hb : Real.log ((q:ℝ)*√(d:ℝ)/2) ≤ M)
    (hZ : ((q:ℝ)*r/2)^(r*(r-1)-1) ≤ Z) :
    Upper.phi q d - Real.log Z ≤ 3*√(d:ℝ)*(√(d:ℝ)-r+1)*M := by
  let x := √(d:ℝ)
  let a := (q:ℝ)*r/2
  let s := r*(r-1)-1
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx0 : 0<x := hr0.trans_le hrx
  have ha0 : 0<a := by dsimp [a]; positivity
  have hsec : 0 < r*(r-1) := Nat.mul_pos (by omega) (by omega)
  have hs : (s:ℝ)=(r:ℝ)*(r-1)-1 := by dsimp [s]; push_cast [Nat.one_le_iff_ne_zero.2 hsec.ne',Nat.one_le_iff_ne_zero.2 (by omega : r≠0)]; rfl
  have hd : x^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdif : 0≤(d:ℝ)-s := by rw [← hd,hs]; change (r:ℝ) ≤ x at hrx; nlinarith [mul_self_le_mul_self hr0.le hrx]
  have hL := Real.log_le_log (pow_pos ha0 s) hZ
  rw [Real.log_pow] at hL
  have hrat := Real.log_le_sub_one_of_pos (div_pos hx0 hr0)
  have hlog : Real.log ((q:ℝ)*x/2)-Real.log a = Real.log (x/r) := by
    rw [← Real.log_div (by positivity) ha0.ne']; congr 1; dsimp [a]; field_simp
  have hsr : (s:ℝ)*Real.log (x/r) ≤ x*(x-r) := by
    have h1 := mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg (α := ℝ) s)
    have h2 : (s:ℝ) ≤ (r:ℝ)*x := by rw [hs]; nlinarith [mul_le_mul_of_nonneg_left hrx hr0.le]
    have h3 : 0 ≤ x/r-1 := by rw [sub_nonneg,le_div_iff₀ hr0,one_mul]; exact hrx
    calc _ ≤ (r:ℝ)*x*(x/r-1) := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
         _ = _ := by field_simp
  have hds : (d:ℝ)-s ≤ 2*x*(x-r+1) := by rw [← hd,hs]; nlinarith [sq_nonneg (x-r)]
  change (d:ℝ)*Real.log ((q:ℝ)*x/2)-Real.log Z ≤ _
  change Real.log ((q:ℝ)*x/2) ≤ M at hb
  calc _ ≤ ((d:ℝ)-s)*Real.log ((q:ℝ)*x/2) + (s:ℝ)*Real.log (x/r) := by rw [←hlog]; nlinarith
       _ ≤ (2*x*(x-r+1))*M + x*(x-r) := add_le_add (mul_le_mul hds hb (by
            apply Real.log_nonneg
            have hh : 1 ≤ (q:ℝ) := by exact_mod_cast hq
            have hh' : 4 ≤ x := (by exact_mod_cast hr : (4:ℝ) ≤ r).trans hrx
            nlinarith [mul_le_mul_of_nonneg_right hh hx0.le]) (by positivity)) hsr
       _ ≤ _ := by
            change _ ≤ 3*x*(x-r+1)*M
            have hh : 0≤x*(x-r+1) := by change (r:ℝ) ≤ x at hrx; positivity
            nlinarith [mul_le_mul_of_nonneg_left hM hh]

public theorem log_base_le {N d q : ℕ} {C : ℝ} (hN : 2≤N) (hd : d≤N) (hq : 0<q)
    (hC : 0≤C) (hpoly : (q:ℝ) ≤ (N:ℝ)^C) : Real.log ((q:ℝ)*√(d:ℝ)/2) ≤ (C+1)*Real.log (2*N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hnp := zero_lt_one.trans_le hn
  have hlN := Real.log_nonneg hn
  have hL := Real.log_le_log hnp (show (N:ℝ)≤2*N by linarith)
  by_cases hd0 : d=0
  · simp only [hd0,Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_div,Real.log_zero]
    exact mul_nonneg (by linarith) (hlN.trans hL)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
  have hx := Real.sqrt_pos.mpr hdp
  have hxs : √(d:ℝ) ≤ (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hnp.le,(by exact_mod_cast hd : (d:ℝ)≤N).trans (by nlinarith)⟩
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlq := Real.log_le_log hq0 hpoly
  rw [Real.log_rpow hnp] at hlq
  refine (Real.log_le_log (by positivity : 0 < (q:ℝ)*√(d:ℝ)/2) (show (q:ℝ)*√(d:ℝ)/2 ≤ q*√(d:ℝ) by nlinarith [mul_nonneg hq0.le hx.le])).trans ?_
  rw [Real.log_mul hq0.ne' hx.ne']
  nlinarith [Real.log_le_log hx hxs,mul_le_mul_of_nonneg_left hL hC]

/-- The logarithmic budget costs at most two square roots eventually. -/
public theorem eventually_logpow_le (B : ℕ) : ∀ᶠ n : ℕ in atTop, (Real.log (2*(n:ℝ)))^B ≤ 2*√(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop := Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) tendsto_natCast_atTop_atTop
  have hh := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : 0<(1/2:ℝ))).bound (c := 1) (by norm_num)
  filter_upwards [ht.eventually hh,eventually_ge_atTop (1:ℕ)] with n hn hn1
  simp only [Real.norm_eq_abs,one_mul,Real.rpow_natCast] at hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hlog := Real.log_nonneg (show 1 ≤ 2*(n:ℝ) by linarith)
  rw [abs_of_nonneg (pow_nonneg hlog _),← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _))

end
end Patience.TourLimit
