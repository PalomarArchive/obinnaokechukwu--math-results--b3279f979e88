module
public import Patience.ButsonMinorPointAnchorWindow

/-! Right scale for Harper §4 at an independent local wave scale.
The original cutoff stays global even in a dyadic row. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The true right scale lies in the comparable-log HT range, with
room for the sixteen-fold covering overshoot. -/
theorem minorHarper_true_local_anchor_window {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      ∀ (W : ℕ), (X:ℝ)^((97:ℝ)/100)≤W → W≤X →
      ∀ (H : ℝ) (j : ℕ), 1≤H → H≤2*(X:ℝ)^((9:ℝ)/20) →
        j∈range (⌊log y/log 2⌋₊+1) →
        let U := (2:ℝ)^j*(2*H)*y
        let Y := ⌊(W:ℝ)/U⌋₊
        (X:ℝ)^((1:ℝ)/2)≤(Y:ℝ) ∧ 16*(Y:ℝ)≤(X:ℝ) := by
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ
  have hX : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hX
  have hcut : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk0).comp hl
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((2*κ:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/100)).bound (c:=1/4) (by norm_num)
  have hTwo : Tendsto (fun X : ℕ => (X:ℝ)^((1:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp hX
  filter_upwards [hTwo.eventually_ge_atTop 2,hX.eventually hsmall,hcut.eventually_ge_atTop (8:ℝ),
    hl.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16:ℕ)] with X hTwo hsmall hy hlog hX16
  dsimp only
  intro W hW hWX H j hH1 hH hj
  let y := saddleCutoff κ X
  let U := (2:ℝ)^j*(2*H)*y
  let Y := ⌊(W:ℝ)/U⌋₊
  have hX4 : (16:ℝ)≤X := by exact_mod_cast hX16
  have hX1 : (1:ℝ)<X := by linarith
  have hX0 := zero_lt_one.trans hX1
  have hy1 : 1≤y := (by norm_num : (1:ℝ)≤8).trans hy
  have hy0 := zero_lt_one.trans_le hy1
  have hH0 := zero_lt_one.trans_le hH1
  have hU : 0<U := by dsimp [U]; positivity
  have hpow := minorHarper_source_shell_pow_le hy1 hj
  have hy2 : y^2 ≤ ((X:ℝ)^((1:ℝ)/100))/4 := by
    change ‖log (X:ℝ)^((2*κ:ℕ):ℝ)‖ ≤
      (1/4)*‖(X:ℝ)^((1:ℝ)/100)‖ at hsmall
    rw [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hsmall
    dsimp [y,saddleCutoff]
    rw [← pow_mul,mul_comm κ 2]
    linarith
  have hUup : U≤(X:ℝ)^((46:ℝ)/100) := by
    have hU' : U≤4*(X:ℝ)^((9:ℝ)/20)*y^2 := by
      dsimp [U]
      have h₁ := mul_le_mul_of_nonneg_right hpow (show 0≤(2*H)*y by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hH (by positivity : 0≤2*y^2)
      nlinarith only [h₁,h₂]
    calc
      _ ≤ 4*(X:ℝ)^((9:ℝ)/20)*y^2 := hU'
      _ ≤ 4*(X:ℝ)^((9:ℝ)/20)*((X:ℝ)^((1:ℝ)/100)/4) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (X:ℝ)^((9:ℝ)/20)*(X:ℝ)^((1:ℝ)/100) := by ring
      _ = _ := by rw [← rpow_add hX0]; norm_num
  have hUlow : 16≤U := by
    have h₂ : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hH1 (by norm_num : (0:ℝ)≤2))
      (by norm_num : (0:ℝ)≤2*1) (by positivity : 0≤(2:ℝ)^j)
    change (16:ℝ)≤(2:ℝ)^j*(2*H)*y
    nlinarith only [mul_le_mul hh hy (by norm_num : (0:ℝ)≤8) (by positivity)]
  have hXU : (X:ℝ)^((51:ℝ)/100)≤(W:ℝ)/U := by
    apply (le_div_iff₀ hU).2
    refine (mul_le_mul_of_nonneg_left hUup (by positivity)).trans ?_
    rw [← rpow_add hX0,show (51:ℝ)/100+46/100=97/100 by norm_num]
    exact hW
  have hXsqrt : (X:ℝ)^((1:ℝ)/2)≤(Y:ℝ) := by
    have hs : 1≤(X:ℝ)^((1:ℝ)/2) := one_le_rpow hX1.le (by norm_num)
    have he : (X:ℝ)^((1:ℝ)/2)*(X:ℝ)^((1:ℝ)/100)=(X:ℝ)^((51:ℝ)/100) := by
      rw [← rpow_add hX0]; norm_num
    have hh := mul_le_mul_of_nonneg_left hTwo (by positivity : 0≤(X:ℝ)^((1:ℝ)/2))
    rw [he] at hh
    have hk : (X:ℝ)^((1:ℝ)/2)+1≤(W:ℝ)/U := by nlinarith only [hh,hXU,hs]
    have hf := Nat.lt_floor_add_one ((W:ℝ)/U)
    change (X:ℝ)^((1:ℝ)/2)≤(⌊(W:ℝ)/U⌋₊:ℝ)
    linarith only [hk,hf]
  refine ⟨hXsqrt,?_⟩
  have hY : (Y:ℝ)≤(W:ℝ)/U := Nat.floor_le (by positivity)
  have hXY := (le_div_iff₀ hU).1 hY
  exact ((mul_le_mul_of_nonneg_right hUlow (by positivity : 0≤(Y:ℝ))).trans
    (by simpa only [mul_comm] using hXY)).trans (by exact_mod_cast hWX)

end
end Patience.Sharp
