module
public import Patience.TourLimitEstimate
public import Patience.OrdersGreedyDensity

/-! # A common asymptotically sharp lower envelope for simultaneous patience -/
open Filter Real
open scoped Topology
namespace Patience.TourLimit
noncomputable section

/-- The dimension loss is at most twice the relative order loss, allowing
for the r-1 directions spent on constants and the omitted closing edge. -/
private theorem exp_loss {x r e : ℝ} (hx : 1≤x) (hr0 : 1≤r) (hr : r≤x)
    (hg : (x-r+2)/x ≤ e) : 0 ≤ 1-(r*(r-1)-1)/x^2 ∧ 1-(r*(r-1)-1)/x^2 ≤ 2*e := by
  have hx0 : 0<x := by linarith
  have hpow : 0 < x^2 := by positivity
  have hle : r*r ≤ x*x := mul_self_le_mul_self (by linarith) hr
  constructor
  · have hratio : (r*(r-1)-1)/x^2 ≤ 1 := (div_le_iff₀ hpow).2 (by nlinarith)
    linarith
  · have hh := (div_le_iff₀ hx0).1 hg
    have hh' := mul_le_mul_of_nonneg_left hh hx0.le
    have hL : x^2 - (r*(r-1)-1) ≤ 2*e*x^2 := by nlinarith [sq_nonneg (x-r)]
    rw [sub_div' hpow.ne',one_mul,div_le_iff₀ hpow]
    exact hL

public theorem scalar_root_lower {n r q : ℕ} {e Z : ℝ} (hn : 0<n) (hr : 4≤r) (hq : 0<q)
    (hrle : (r:ℝ) ≤ √(n:ℝ)) (hg : (√(n:ℝ)-r+2)/√(n:ℝ) ≤ e)
    (hz : ((q:ℝ)*r/2)^(r*(r-1)-1) ≤ Z) :
    (q:ℝ)/2*(1-e)*Real.exp (-(2*(e*Real.log (q*√(n:ℝ))))) ≤ Z^(1/(n:ℝ))/√(n:ℝ) := by
  let x := √(n:ℝ)
  let a := (q:ℝ)*r/2
  let s := r*(r-1)-1
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hrr : 4 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx0 : 0<x := Real.sqrt_pos.mpr hnr
  have hsx : x^2 = (n:ℝ) := Real.sq_sqrt hnr.le
  have ha : 1≤a := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) r)]
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hsec : 0 < r*(r-1) := Nat.mul_pos (by omega) (by omega)
  have hs : (s:ℝ)=(r:ℝ)*(r-1)-1 := by dsimp [s]; push_cast [Nat.one_le_iff_ne_zero.2 hsec.ne',Nat.one_le_iff_ne_zero.2 (by omega : r≠0)]; rfl
  have ⟨hd0,hd1⟩ := exp_loss (x := x) (r := (r:ℝ)) (by change (r:ℝ) ≤ x at hrle; linarith)
    (by linarith) hrle hg
  rw [hsx,← hs] at hd0 hd1
  have hlogs : Real.log a ≤ Real.log (q*x) := Real.log_le_log ha0 (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hrle (Nat.cast_nonneg (α := ℝ) q)])
  have herr := mul_le_mul hd1 hlogs (Real.log_nonneg ha) (by linarith)
  have hexp : Real.exp (-(2*(e*Real.log (q*x)))) ≤
      Real.exp (-((1-(s:ℝ)/n)*Real.log a)) := Real.exp_le_exp.mpr (by linarith)
  have hrx : 1-e ≤ (r:ℝ)/x := (le_div_iff₀ hx0).mpr (by
    have hh := (div_le_iff₀ hx0).mp hg
    linarith)
  change _ ≤ Z^(1/(n:ℝ))/x
  calc (q:ℝ)/2*(1-e)*Real.exp (-(2*(e*Real.log (q*x)))) ≤
      ((q:ℝ)/2*((r:ℝ)/x))*Real.exp (-((1-(s:ℝ)/n)*Real.log a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrx (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    _ = (a^s)^(1/(n:ℝ))/x := by
      rw [Real.rpow_def_of_pos (pow_pos ha0 _) _,Real.log_pow]
      rw [show (s:ℝ)*Real.log a*(1/(n:ℝ)) = Real.log a + -((1-(s:ℝ)/n)*Real.log a) by ring,
        Real.exp_add,Real.exp_log ha0]
      dsimp [a]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow (pow_nonneg ha0.le _) hz (by positivity)) hx0.le

/-- Source-sized quantitative lower envelope, simultaneously for P and U,
obtained from the actual finite greedy density and the actual explicit game. -/
public theorem root_eventually_lower {q : ℕ} (hq : 0 < q) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 ((q:ℝ)/2)) ∧ ∀ᶠ n : ℕ in atTop,
        L n ≤ (U q 1 n)^(1/(n:ℝ))/√(n:ℝ) ∧ L n ≤ (P q 1 n n)^(1/(n:ℝ))/√(n:ℝ) := by
  obtain ⟨C,hC,hav⟩ := Orders.eventually_available 1
  let x (n : ℕ) := √(n:ℝ)
  have hx : Tendsto x atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let L (n : ℕ) := (q:ℝ)/2*(1-err C (x n))*Real.exp (-(2*(err C (x n)*Real.log (q*x n))))
  have hE := (err_tendsto C).comp hx
  have hLE := (err_log_tendsto C (by exact_mod_cast hq : 0 < (q:ℝ))).comp hx
  refine ⟨L,?_,?_⟩
  · have hh := ((tendsto_const_nhds (x := (q:ℝ)/2)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hE)).mul
        (Real.continuous_exp.tendsto _ |>.comp ((hLE.const_mul 2).neg))
    simpa only [L,Function.comp_def,mul_zero,neg_zero,Real.exp_zero,sub_zero,mul_one] using hh
  · filter_upwards [tendsto_room.eventually hav,eventually_ge_atTop 256,hE.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hgot hn he
    obtain ⟨r,har,hrle,hgap⟩ := hgot
    obtain ⟨_,hfit,_,hbound⟩ := room_bounds (show 16 ≤ n by omega)
    have ⟨hl,hg⟩ := relative_gap hC hn hrle hgap
    change err C (x n)<1/2 at he
    change (x n)-(r:ℝ) ≥ 0 at hl
    change (x n-r+2)/x n ≤ err C (x n) at hg
    have hx16 : 16 ≤ x n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hx0 : 0 < x n := by linarith
    have hr : 4 ≤ r := by
      have hh := (div_le_iff₀ hx0).mp hg
      have hh' := mul_lt_mul_of_pos_right he hx0
      exact_mod_cast (by linarith : 4 ≤ (r:ℝ))
    let _ : NeZero n := ⟨by omega⟩
    have hfit' : r^2+r+0+3 ≤ n := by simpa only [add_zero] using (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hrle _) hrle) 3).trans hfit
    obtain ⟨hu,hp⟩ := tour_lower_U_P (t := 0) hr har hq hfit' (m := n) (n := n) le_rfl le_rfl
    exact ⟨scalar_root_lower (by omega) hr hq (by linarith) hg hu,
           scalar_root_lower (by omega) hr hq (by linarith) hg hp⟩

end
end Patience.TourLimit
