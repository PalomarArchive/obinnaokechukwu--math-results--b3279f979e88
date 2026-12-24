module
public import Patience.EqualizerVotingMaximum
public import Patience.TourRootLower
public import Patience.UpperUniform

/-! # The sharp root scale for minimum-sum voting -/
open Filter Real
open scoped Topology BigOperators
namespace Patience.Voting

public theorem tour_le_W {r n : ℕ} (hr : 4≤r) (ha : Orders.Available r) (hfit : r^2+r+3≤n) :
    ((r:ℝ)/2)^(r*(r-1)-1)≤(W n:ℝ) := by
  cases r with
  | zero => omega
  | succ j =>
    let p := n-((j+1)^2+(j+1)+3)
    have hc : Fintype.card (TourBorder.TourAction j p)=n := by
      rw [TourBorder.card_tourAction]; dsimp [p]; omega
    obtain ⟨H,hg,hl,hr',hs⟩ := ha.real_table
    obtain ⟨X,Y,hX,_,_,hb⟩ := tour_voting (by omega : 3≤j) H hg hl hr' hs p
    simp only [Nat.add_one_sub_one]
    exact hb.trans (by push_cast at *; exact_mod_cast certified_le_W hc hX)

/-- Root-level upper envelope for any quantity bounded by the binary
height bound; the first-order constant is not lost in taking the root. -/
public theorem height_root_limit :
    Tendsto (fun n : ℕ => (Upper.heightBound 1 n)^(1/(n:ℝ))/√(n:ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have ha := (tendsto_rpow_div_mul_add 1 2 0 (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (1/4:ℝ)
  have hc := ha.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hb)
  simp only [zero_add,one_mul] at hc
  have hquarter : √(1/4:ℝ)=1/2 := by rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hquarter] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  change (n:ℝ)^(1/(2*(n:ℝ)+0))*√((n:ℝ)⁻¹+1/4)=_
  rw [Upper.heightBound,Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
    ←Real.rpow_natCast (Real.sqrt _) n,←Real.rpow_mul (Real.sqrt_nonneg _),
    show (n:ℝ)*(1/n)=1 by field_simp, Real.rpow_one]
  have h1 : (√(n:ℝ))^(1/(n:ℝ))=(n:ℝ)^(1/(2*(n:ℝ)+0)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn'.le]; congr 1; ring
  rw [h1, mul_div_assoc,←Real.sqrt_div (by positivity)]
  congr 2
  field_simp

/-- W is the actual attained maximum; no external precision hypothesis
is required for its root limit. -/
public theorem voting_limit : Tendsto (fun n : ℕ => (W n:ℝ)^(1/(n:ℝ))/√(n:ℝ))
    atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨C,hC,hav⟩ := Orders.eventually_available 1
  let x (n : ℕ) := √(n:ℝ)
  have hx : Tendsto x atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let L (n : ℕ) := (1/2:ℝ)*(1-TourLimit.err C (x n))*Real.exp (-(2*(TourLimit.err C (x n)*Real.log (x n))))
  have hE := (TourLimit.err_tendsto C).comp hx
  have hLE := (TourLimit.err_log_tendsto C (q:=1) zero_lt_one).comp hx
  simp only [one_mul] at hLE
  have hL : Tendsto L atTop (𝓝 (1/2:ℝ)) := by
    have hh := ((tendsto_const_nhds (x := (1/2:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hE)).mul
        (Real.continuous_exp.tendsto _ |>.comp ((hLE.const_mul 2).neg))
    simpa only [L,Function.comp_def,mul_zero,neg_zero,Real.exp_zero,sub_zero,mul_one] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL height_root_limit _
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (W_upper n) (by positivity)) (Real.sqrt_nonneg _))
  filter_upwards [TourLimit.tendsto_room.eventually hav,eventually_ge_atTop 256,hE.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hgot hn he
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
  have hb := tour_le_W hr ha hfit'
  simpa only [Nat.cast_one,one_mul] using TourLimit.scalar_root_lower (by omega : 0<n) hr (by decide : 0<1)
    (by linarith : (r:ℝ) ≤ x n) hg (by simpa only [Nat.cast_one,one_mul] using hb)
end Patience.Voting
