module
public import Patience.ButsonMajorPerronRestrictedDamping
public import Patience.ButsonMinorPointVarianceRange

/-! # The same fixed polylog cutoff throughout a comparable-log window -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- A fixed compact saddle range for every x in the window, with the
same cutoff throughout. Uses the checked fixed-exponent prime sum. -/
theorem smoothSaddle_polylog_window {κ : ℕ} (hκ : 8≤κ) {δ : ℝ} (hδ : 0<δ) :
    ∃ b : ℝ, b<1 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)^δ≤x → x≤N →
        (1/2:ℝ)≤smoothSaddle x (saddleCutoff κ N) ∧
        smoothSaddle x (saddleCutoff κ N)≤b := by
  have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
  have hk8 : (8:ℝ)≤κ := by exact_mod_cast hκ
  let b := 1-1/(2*(κ:ℝ))
  have hb1 : b<1 := sub_lt_self _ (by positivity)
  have hb : 0<b := sub_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))
  have hlow : (1/2:ℝ)<1-1/(κ:ℝ) := by
    have H := (div_lt_iff₀ hk).2 (show (1:ℝ)<(1/2)*(κ:ℝ) by linarith)
    linarith
  let C := (1-(2:ℝ)^(-b))⁻¹ * (log 4/(1-b))
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun n : ℕ => C*(log (n:ℝ))^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp hlog).const_mul C
  refine ⟨b,hb1,?_⟩
  filter_upwards [saddleCutoff_admissible (by omega : 0<κ),eventually_ge_atTop (2:ℕ),
    hE.eventually_lt_const hδ,
    smoothSaddle_eventually_lower_test (by omega : 0<κ) (by norm_num : (0:ℝ)<1/2) hlow]
    with N hY hN hsmall hlo x hx₁ hx₂
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ : (0:ℝ)<N := zero_lt_one.trans hN₁
  have hx : 1<x := (one_lt_rpow hN₁ hδ).trans_le hx₁
  have hL := log_pos hN₁
  let y := saddleCutoff κ N
  have hh : δ*log (N:ℝ)≤log x := by
    have hh := log_le_log (rpow_pos_of_pos hN₀ δ) hx₁
    rw [log_rpow hN₀] at hh
    exact hh
  refine ⟨hlo.trans (smoothSaddle_antitone_first hx hx₂ hY.1),?_⟩
  have hp : y^(1-b)/log (N:ℝ)=(log (N:ℝ))^(-(1/2):ℝ) := by
    unfold y saddleCutoff
    rw [← rpow_natCast,← rpow_mul hL.le]
    have H := rpow_sub hL ((κ:ℝ)*(1-b)) 1
    rw [rpow_one] at H
    rw [← H]
    congr 1
    unfold b
    field_simp
    ring
  have hprime : saddlePrimeSum y b < log x := by
    refine (saddlePrimeSum_upper_fixed hb hb1 hY.1).trans_lt (?_ : C*y^(1-b)<log x)
    apply lt_of_lt_of_le _ hh
    rw [← div_lt_iff₀ hL, mul_div_assoc, hp]
    exact hsmall
  by_contra! h
  have he := (saddlePrimeSum_strictAntiOn hY.1) hb (smoothSaddle_spec hx hY.1).1 h
  rw [(smoothSaddle_spec hx hY.1).2] at he
  exact lt_asymm he hprime

end
end Patience.Sharp
