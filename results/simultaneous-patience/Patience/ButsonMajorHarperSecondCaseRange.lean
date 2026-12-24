module
public import Patience.ButsonMajorHarperNormalGeneralRectangle

@[expose] public section
namespace Patience.Sharp
open Real Set Filter
open scoped Topology
noncomputable section

/-- The actual fixed-polylog short strip is eventually in Appendix
A.1's second case. The saddle stays uniformly below one. -/
theorem smoothHarperSaddle_eventually_second_case {κ : ℕ} (hκ : 8≤κ) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let ε := 5*c/(4*log y)
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ σ≤smoothSaddle x y, 99/100*ε<1-σ := by
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window hκ (show (0:ℝ)<1/2 by norm_num)
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop :=
    (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  have hLog : Tendsto (fun N => log (saddleCutoff κ N)) atTop atTop :=
    tendsto_log_atTop.comp hY
  have hE : Tendsto (fun N => (99/100:ℝ)*(5*c/(4*log (saddleCutoff κ N)))) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp (hLog.const_mul_atTop (by norm_num : (0:ℝ)<4))).const_mul
      ((99/100:ℝ)*(5*c))
    simpa only [Function.comp_def,div_eq_mul_inv,mul_assoc,mul_zero] using H
  filter_upwards [hWin,hE.eventually_lt_const (sub_pos.mpr hb)] with N hW hS
  dsimp only
  intro x hxL hxU σ hσ
  exact hS.trans_le (sub_le_sub_left (hσ.trans (hW x hxL hxU).2) 1)

end
end Patience.Sharp
