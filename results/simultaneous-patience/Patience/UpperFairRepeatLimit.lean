module
public import Patience.UpperFairRepeatRound

/-! # Exact rank-one roundedness root limit without fairness -/
open Real Filter
open scoped Topology ENNReal
namespace Patience.Fair

public theorem height_normalized {q : ℝ} {n : ℕ} (hn : 0<n) :
    (Upper.heightBound q n)^(1/(n:ℝ))/√(n:ℝ) =
      (n:ℝ)^(1/(2*(n:ℝ)))*√(1/(n:ℝ)+q^2/4) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha : (0:ℝ)≤1+n*q^2/4 := by positivity
  rw [Upper.heightBound, Real.mul_rpow (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _),
    ←Real.rpow_natCast (√(1+n*q^2/4)) n,←Real.rpow_mul (Real.sqrt_nonneg _),
    show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one,mul_div_assoc,
    ←Real.sqrt_div ha]
  have h1 : (1+(n:ℝ)*q^2/4)/n=1/n+q^2/4 := by field_simp
  rw [h1,Real.sqrt_eq_rpow,←Real.rpow_mul hn'.le]
  congr 2; ring

/-- Unrestricted and unique fully mixed subclasses have the same rank-one
least-denominator asymptotic as patience. The parameter q is the
conditional win-payoff grid, not the transition denominator. -/
public theorem repeat_roundedness_limit {q : ℕ} (hq : 0<q) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ<1)
    (full : Bool) :
    Tendsto (fun n : ℕ => (repeatRound q n hq ρ hρ hr full).toReal^(1/(n:ℝ))/√(n:ℝ))
      atTop (𝓝 ((q:ℝ)/2)) := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  let H (n : ℕ) := (n:ℝ)^(1/(2*(n:ℝ)))*√(1/(n:ℝ)+(q:ℝ)^2/4)
  have hlim : Tendsto H atTop (𝓝 ((q:ℝ)/2)) := by
    have h₁ := (tendsto_rpow_div_mul_add 1 2 0 (by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h₂ := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const ((q:ℝ)^2/4)
    have hh := h₁.mul (Real.continuous_sqrt.tendsto _ |>.comp h₂)
    have he : √((q:ℝ)^2/4)=(q:ℝ)/2 := by rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hq'.le,show Real.sqrt 4=2 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
    simpa only [H,Function.comp_apply,Function.comp_def,add_zero,one_div,zero_add,one_mul,he] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (simultaneous_patience_limit hq).1 hlim
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨hl,hu⟩ := repeat_round_bounds (n:=n) hq ρ hρ hr full
    have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
    have hU : 0≤Uq q n := (Nat.cast_nonneg (α:=ℝ) n).trans (order_le_U hq (by decide) hn)
    have hh := ENNReal.toReal_mono hne hl
    rw [ENNReal.toReal_ofReal hU] at hh
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hU hh (by positivity)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (repeat_round_bounds (n:=n) hq ρ hρ hr full).2
    have hh0 : 0≤Upper.heightBound q n := by unfold Upper.heightBound; positivity
    rw [ENNReal.toReal_ofReal hh0] at hh
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hh (by positivity)) (Real.sqrt_nonneg _)).trans_eq (height_normalized hn)
end Patience.Fair
