module
public import Patience.ButsonMinorPointFiniteScaleRouting

/-! # Harper right anchor lies in the restricted HT window

For the actual medium-height source range H=q(1+|δX|)≤2X^(.1),
the actual floored right cutoff remains ≥√X. Every endpoint up
to sixteen times that cutoff is also ≤X. Fixed polylog y makes
both facts automatic uniformly over the literal dyadic shells. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The true right scale lies in the comparable-log HT range, with
room for the sixteen-fold covering overshoot. -/
theorem minorHarper_true_anchor_window {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      ∀ (H : ℝ) (j : ℕ), 1≤H → H≤2*(X:ℝ)^((1:ℝ)/10) →
        j∈range (⌊log y/log 2⌋₊+1) →
        let U := (2:ℝ)^j*(2*H)*y
        let Y := ⌊(X:ℝ)/U⌋₊
        (X:ℝ)^((1:ℝ)/2)≤(Y:ℝ) ∧ 16*(Y:ℝ)≤(X:ℝ) := by
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ
  have hX : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hX
  have hcut : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk0).comp hl
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((2*κ:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/10)).bound (c:=1/4) (by norm_num)
  filter_upwards [hX.eventually hsmall,hcut.eventually_ge_atTop (8:ℝ),
    hl.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16:ℕ)] with X hsmall hy hlog hX16
  dsimp only
  intro H j hH1 hH hj
  let y := saddleCutoff κ X
  let U := (2:ℝ)^j*(2*H)*y
  let Y := ⌊(X:ℝ)/U⌋₊
  have hX4 : (16:ℝ)≤X := by exact_mod_cast hX16
  have hX1 : (1:ℝ)<X := by linarith
  have hX0 := zero_lt_one.trans hX1
  have hy1 : 1≤y := (by norm_num : (1:ℝ)≤8).trans hy
  have hy0 := zero_lt_one.trans_le hy1
  have hH0 := zero_lt_one.trans_le hH1
  have hU : 0<U := by dsimp [U]; positivity
  have hpow := minorHarper_source_shell_pow_le hy1 hj
  have hy2 : y^2 ≤ ((X:ℝ)^((1:ℝ)/10))/4 := by
    change ‖log (X:ℝ)^((2*κ:ℕ):ℝ)‖ ≤
      (1/4)*‖(X:ℝ)^((1:ℝ)/10)‖ at hsmall
    rw [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hsmall
    dsimp [y,saddleCutoff]
    rw [← pow_mul,mul_comm κ 2]
    linarith
  have hUup : U≤(X:ℝ)^((1:ℝ)/4) := by
    have hU' : U≤4*(X:ℝ)^((1:ℝ)/10)*y^2 := by
      dsimp [U]
      have h₁ := mul_le_mul_of_nonneg_right hpow (show 0≤(2*H)*y by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hH (by positivity : 0≤2*y^2)
      nlinarith only [h₁,h₂]
    calc
      _ ≤ 4*(X:ℝ)^((1:ℝ)/10)*y^2 := hU'
      _ ≤ 4*(X:ℝ)^((1:ℝ)/10)*((X:ℝ)^((1:ℝ)/10)/4) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (X:ℝ)^((1:ℝ)/10)*(X:ℝ)^((1:ℝ)/10) := by ring
      _ = (X:ℝ)^((1:ℝ)/5) := by rw [← rpow_add hX0]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
  have hUlow : 16≤U := by
    have h₂ : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hH1 (by norm_num : (0:ℝ)≤2))
      (by norm_num : (0:ℝ)≤2*1) (by positivity : 0≤(2:ℝ)^j)
    change (16:ℝ)≤(2:ℝ)^j*(2*H)*y
    nlinarith only [mul_le_mul hh hy (by norm_num : (0:ℝ)≤8) (by positivity)]
  have hXU : (X:ℝ)^((3:ℝ)/4)≤(X:ℝ)/U := by
    apply (le_div_iff₀ hU).2
    refine (mul_le_mul_of_nonneg_left hUup (by positivity)).trans_eq ?_
    rw [← rpow_add hX0]
    norm_num
  have hXsqrt : (X:ℝ)^((1:ℝ)/2)≤(Y:ℝ) := by
    have h16 : (2:ℝ)≤(X:ℝ)^((1:ℝ)/4) := by
      have h := rpow_le_rpow (by norm_num : (0:ℝ)≤16) hX4 (by norm_num : (0:ℝ)≤1/4)
      refine le_trans ?_ h
      rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num)]
      norm_num
    have hs : 1≤(X:ℝ)^((1:ℝ)/2) := one_le_rpow hX1.le (by norm_num)
    have he : (X:ℝ)^((1:ℝ)/2)*(X:ℝ)^((1:ℝ)/4)=(X:ℝ)^((3:ℝ)/4) := by
      rw [← rpow_add hX0]; norm_num
    have hh := mul_le_mul_of_nonneg_left h16 (by positivity : 0≤(X:ℝ)^((1:ℝ)/2))
    rw [he] at hh
    have hk : (X:ℝ)^((1:ℝ)/2)+1≤(X:ℝ)/U := by nlinarith only [hh,hXU,hs]
    have hf := Nat.lt_floor_add_one ((X:ℝ)/U)
    change (X:ℝ)^((1:ℝ)/2)≤(⌊(X:ℝ)/U⌋₊:ℝ)
    linarith only [hk,hf]
  refine ⟨hXsqrt,?_⟩
  have hY : (Y:ℝ)≤(X:ℝ)/U := Nat.floor_le (by positivity)
  have hXY := (le_div_iff₀ hU).1 hY
  exact (mul_le_mul_of_nonneg_right hUlow (by positivity : 0≤(Y:ℝ))).trans (by simpa only [mul_comm] using hXY)

end
end Patience.Sharp
