module
public import Patience.BiasExtremum
public import Patience.TourRootLower

/-! # The unconditional least-bias root limit of §7.1 -/
open Filter Real
open scoped Topology
namespace Patience.Bias
noncomputable section

private theorem height_root_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (Upper.heightBound q n)^(1/(n:ℝ))/√(n:ℝ))
      atTop (𝓝 ((q:ℝ)/2)) := by
  have ha := (tendsto_rpow_div_mul_add 1 2 0 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add_const ((q:ℝ)^2/4)
  have hc := ha.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hb)
  simp only [zero_add,one_mul] at hc
  have hquart : √((q:ℝ)^2/4)=(q:ℝ)/2 := by
    rw [show (q:ℝ)^2/4=((q:ℝ)/2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hquart] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  change (n:ℝ)^(1/(2*(n:ℝ)+0))*√((n:ℝ)⁻¹+(q:ℝ)^2/4)=_
  rw [Upper.heightBound,Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
    ←Real.rpow_natCast (Real.sqrt _) n,←Real.rpow_mul (Real.sqrt_nonneg _),
    show (n:ℝ)*(1/n)=1 by field_simp, Real.rpow_one]
  have h1 : (√(n:ℝ))^(1/(n:ℝ))=(n:ℝ)^(1/(2*(n:ℝ)+0)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn'.le]; congr 1; ring
  rw [h1,mul_div_assoc,←Real.sqrt_div (by positivity)]
  congr 2
  field_simp

/-- In reciprocal form, the tour gives the lower envelope and the actual
shared denominator height gives the upper envelope. -/
public theorem Delta_inv_root_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ((Delta q n)⁻¹)^(1/(n:ℝ))/√(n:ℝ))
      atTop (𝓝 ((q:ℝ)/2)) := by
  obtain ⟨C,hC,hav⟩ := Orders.eventually_available 1
  let x (n : ℕ) := √(n:ℝ)
  have hx : Tendsto x atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let L (n : ℕ) := (q:ℝ)/2*(1-TourLimit.err C (x n))*
    Real.exp (-(2*(TourLimit.err C (x n)*Real.log (q*x n))))
  have hE := (TourLimit.err_tendsto C).comp hx
  have hLE := (TourLimit.err_log_tendsto C (by exact_mod_cast hq : 0 <(q:ℝ))).comp hx
  have hL : Tendsto L atTop (𝓝 ((q:ℝ)/2)) := by
    have hh := ((tendsto_const_nhds (x := (q:ℝ)/2)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hE)).mul
      (Real.continuous_exp.tendsto _ |>.comp ((hLE.const_mul 2).neg))
    simpa only [L,Function.comp_def,mul_zero,neg_zero,Real.exp_zero,sub_zero,mul_one] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL (height_root_limit hq) ?_ ?_
  · filter_upwards [TourLimit.tendsto_room.eventually hav,eventually_ge_atTop 256,
      hE.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hgot hn he
    obtain ⟨r,ha,hrle,hgap⟩ := hgot
    obtain ⟨_,hfit,_,_⟩ := TourLimit.room_bounds (show 16 ≤ n by omega)
    have ⟨hl,hg⟩ := TourLimit.relative_gap hC hn hrle hgap
    change TourLimit.err C (x n)<1/2 at he
    change (x n)-(r:ℝ) ≥ 0 at hl
    change (x n-r+2)/x n ≤ TourLimit.err C (x n) at hg
    have hx16 : 16 ≤ x n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hx0 : 0<x n := by linarith
    have hr : 4 ≤ r := by
      have hh := (div_le_iff₀ hx0).mp hg
      have hh' := mul_lt_mul_of_pos_right he hx0
      exact_mod_cast (by linarith : 4 ≤ (r:ℝ))
    have hfit' := (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hrle 2) hrle) 3).trans hfit
    exact TourLimit.scalar_root_lower (by omega : 0<n) hr hq (by linarith) hg
      (tour_le_Delta_inv hq hr ha hfit')
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (inv_nonneg.mpr (Delta_pos hq hn).le) (Delta_inv_le_height hq hn) (by positivity))
      (Real.sqrt_nonneg _)

/-- For fixed positive q, √n times the nth root of the smallest nonzero
bias tends to 2/q, with no short-order premise. -/
public theorem Delta_root_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => √(n:ℝ)*(Delta q n)^(1/(n:ℝ))) atTop (𝓝 (2/(q:ℝ))) := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have h := (Delta_inv_root_limit hq).inv₀ (show ((q:ℝ)/2)≠0 by positivity)
  rw [show ((q:ℝ)/2)⁻¹=2/(q:ℝ) by rw [inv_div]] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.inv_rpow (Delta_pos hq hn).le,inv_div,div_inv_eq_mul]
end
end Patience.Bias
