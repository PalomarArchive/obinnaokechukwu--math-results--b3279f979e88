module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Vanishing of the source's explicit error scale

With `y = (log N)^κ`, the reciprocal of the parameter `u_y` in
Drappeau–Shao (2.6) in the published version, (2.8) in arXiv v1, tends to zero. This controls the scale, not the
assertion of Theorem 2.4 that the representation-count error is on it. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

/-- The exact quantity `u_y⁻¹` from the published (2.6), under the polylogarithmic
specialization. The small-`N` totalizations do not affect its limit. -/
noncomputable def threeSmoothErrorScale (κ N : ℕ) : ℝ :=
  let y := (log (N : ℝ)) ^ κ
  let u := log (N : ℝ) / log y
  min (1 / u) (log (1 + u) / log y)

/-- As the cutoff grows with fixed positive exponent, the error scale
from Theorem 2.4 vanishes. -/
theorem threeSmoothErrorScale_tendsto {κ : ℕ} (hκ : 0 < κ) :
    Tendsto (threeSmoothErrorScale κ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have huv : Tendsto (fun n : ℕ => (κ : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog).const_mul (κ : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, 1 < log (n : ℝ) :=
    hlog.eventually_gt_atTop 1
  apply squeeze_zero' _ _ huv
  · filter_upwards [hev] with n hn
    have hky : 1 < (log (n : ℝ)) ^ κ := one_lt_pow₀ hn hκ.ne'
    have hly : 0 < log ((log (n : ℝ)) ^ κ) := log_pos hky
    have hu : 0 < log (n : ℝ) / log ((log (n : ℝ)) ^ κ) :=
      div_pos (zero_lt_one.trans hn) hly
    exact le_min (by positivity) (div_nonneg (log_nonneg (by linarith)) hly.le)
  · filter_upwards with n
    dsimp [threeSmoothErrorScale]
    apply (min_le_left _ _).trans
    rw [one_div_div, log_pow, mul_div_assoc]

/-- The error estimate stated in Theorem 2.4, *if available* for the
representation formula, supplies the vanishing error needed downstream. -/
theorem threeSmoothError_tendsto_of_abs_bound {κ : ℕ} (hκ : 0 < κ)
    (err : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, |err n| ≤ C * threeSmoothErrorScale κ n) :
    Tendsto err atTop (𝓝 0) := by
  apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h)
  simpa using (threeSmoothErrorScale_tendsto hκ).const_mul C

end Patience.Sharp
