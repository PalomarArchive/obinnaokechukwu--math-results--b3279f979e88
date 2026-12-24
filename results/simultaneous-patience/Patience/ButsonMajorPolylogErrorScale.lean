module
public import Patience.ButsonAnalyticError
public import Patience.ButsonAnalyticSaddle
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The exact source error-scale branch in the fixed-polylog regime -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- In the fixed-polylog regime the literal source minimum chooses
its 1/u branch. Thus the checked principal error at log(y)/log(N)
fits the exact scale in the final conditional circle assembly. -/
theorem threeSmoothErrorScale_polylog_eq {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop,
      threeSmoothErrorScale κ N=log (saddleCutoff κ N)/log (N:ℝ) := by
  let L (N : ℕ) := log (N:ℝ)
  let y := saddleCutoff κ
  let v (N : ℕ) := log (y N)
  have hκ₀ : (0:ℝ)<κ := by exact_mod_cast hκ
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHalf := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (c:=(κ:ℝ)⁻¹) (by positivity)
  have hV : ∀ᶠ N : ℕ in atTop, v N≤√(L N) := by
    filter_upwards [hL.eventually hHalf,hL.eventually_ge_atTop 1] with N hN h₁
    have hlog₀ : 0≤log (L N) := log_nonneg h₁
    have h' : log (L N)≤(κ:ℝ)⁻¹*√(L N) := by
      simpa only [Real.norm_eq_abs,← sqrt_eq_rpow,abs_of_nonneg hlog₀,
        abs_of_nonneg (sqrt_nonneg _)] using hN
    change log ((L N)^κ)≤_
    rw [log_pow]
    exact (mul_le_mul_of_nonneg_left h' hκ₀.le).trans_eq
      (by rw [← mul_assoc,mul_inv_cancel₀ hκ₀.ne',one_mul])
  filter_upwards [hV,hL.eventually_gt_atTop 1,
    (tendsto_sqrt_atTop.comp hL).eventually_ge_atTop (exp 1)] with N hV hL₁ hLE
  let u := L N/v N
  have hL₀ := zero_lt_one.trans hL₁
  have hY : 1<y N := one_lt_pow₀ hL₁ hκ.ne'
  have hv : 0<v N := log_pos hY
  have hS : 0<√(L N) := sqrt_pos.mpr hL₀
  have hV₂ : (v N)^2≤L N :=
    (pow_le_pow_left₀ hv.le hV 2).trans_eq (sq_sqrt hL₀.le)
  have hUS : √(L N)≤u := by
    apply (le_div_iff₀ hv).mpr
    exact (mul_le_mul_of_nonneg_left hV hS.le).trans_eq
      (by rw [← pow_two,sq_sqrt hL₀.le])
  have hu : exp 1≤u := hLE.trans hUS
  have hlogU : 1≤log (1+u) := by
    calc
      1 = log (exp 1) := (log_exp _).symm
      _ ≤ _ := log_le_log (exp_pos _) (hu.trans (le_add_of_nonneg_left zero_le_one))
  have hBranch : v N/L N≤log (1+u)/v N := by
    calc
      _ ≤ 1/v N := by
        apply (div_le_div_iff₀ hL₀ hv).mpr
        rwa [one_mul,← pow_two]
      _ ≤ _ := div_le_div_of_nonneg_right hlogU hv.le
  change min (1/(L N/v N)) (log (1+L N/v N)/v N)=v N/L N
  rw [one_div_div]
  exact min_eq_left hBranch

end
end Patience.Sharp
