module
public import Patience.ButsonMinorMomentSpacingSmooth
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The small disjoint-window step for the circle large sieve. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory
noncomputable section

/-- The characteristic function of the actual central circle interval. -/
def momentSpacingWindow (N : ℕ) : UnitAddCircle → ℂ :=
  (Metric.closedBall (0:UnitAddCircle) (1/(6*(N:ℝ)))).indicator (fun _ => 1)

/-- The Fourier coefficient of the central window stays at least
half its mass over all positive frequencies below N. -/
theorem momentSpacingWindow_fourier_norm_lower {N : ℕ} (hN : 0<N)
    {n : ℕ} (hn : n<N) :
    1/(6*(N:ℝ)) ≤ ‖AddCircle.fourierCoeff (momentSpacingWindow N) (n:ℤ)‖ := by
  let U := Metric.closedBall (0:UnitAddCircle) (1/(6*(N:ℝ)))
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hf : Integrable (momentSpacingWindow N) AddCircle.haarAddCircle :=
    (integrable_const (1:ℂ)).indicator hU
  apply le_trans ?_ (Complex.re_le_norm _)
  rw [AddCircle.fourierCoeff]
  change _ ≤ RCLike.re (∫ x : UnitAddCircle, AddCircle.fourier (-(n:ℤ)) x •
    momentSpacingWindow N x ∂AddCircle.haarAddCircle)
  rw [← integral_re (hf.fourier_smul (-(n:ℤ)))]
  have hi : Integrable (U.indicator (fun _ => (1/2:ℝ))) AddCircle.haarAddCircle :=
    (integrable_const _).indicator hU
  have hle : ∀ x : UnitAddCircle, U.indicator (fun _ => (1/2:ℝ)) x ≤
      (AddCircle.fourier (-(n:ℤ)) x • momentSpacingWindow N x).re := by
    intro x
    change _ ≤ (AddCircle.fourier (-(n:ℤ)) x • U.indicator (fun _ => (1:ℂ)) x).re
    by_cases hx : x∈U
    · have hxs : ‖x‖≤1/(6*(N:ℝ)) := by simpa [U,Metric.mem_closedBall,dist_eq_norm] using hx
      simp only [indicator_of_mem hx,smul_eq_mul,mul_one,
        AddCircle.fourier_neg,Complex.conj_re]
      exact momentFourier_real_lower N hN x hxs n hn
    · simp only [indicator_of_notMem hx,smul_zero,Complex.zero_re,le_refl]
  have ht := integral_mono hi ((hf.fourier_smul (-(n:ℤ))).re) hle
  rw [integral_indicator hU,setIntegral_const,momentSpacingCentral_mass hN,smul_eq_mul] at ht
  have hcalc : (1/(3*(N:ℝ))) * (1/2) = 1/(6*(N:ℝ)) := by ring
  exact hcalc ▸ ht

private theorem fourier_window_translate (f : UnitAddCircle → ℂ) (n : ℤ) (a : UnitAddCircle) :
    AddCircle.fourierCoeff (fun t => f (t-a)) n =
      AddCircle.fourier (-n) a * AddCircle.fourierCoeff f n := by
  have he (t : UnitAddCircle) :
      AddCircle.fourier (-n) (t+a) = AddCircle.fourier (-n) a * AddCircle.fourier (-n) t := by
    simp only [AddCircle.fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
    ring
  simp only [AddCircle.fourierCoeff,smul_eq_mul]
  rw [←integral_add_right_eq_self (fun t : UnitAddCircle =>
    AddCircle.fourier (-n) t * f (t-a)) a,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [add_sub_cancel_right,he,mul_assoc]

/-- Sum of the actual phase-localized characteristic windows. -/
def momentSpacingWindowWave (N : ℕ) (T : Finset UnitAddCircle) : UnitAddCircle → ℂ :=
  ∑ a∈T, (fun x => momentSpacingWindow N (x-a))

/-- Packet of translated windows encodes the genuine phase Fourier sum
as a product, over every integer frequency. -/
theorem momentSpacingWindowWave_fourier (N : ℕ) (T : Finset UnitAddCircle) (n : ℤ) :
    AddCircle.fourierCoeff (momentSpacingWindowWave N T) n =
      momentPhaseFourier T (-n) * AddCircle.fourierCoeff (momentSpacingWindow N) n := by
  have hf : Integrable (momentSpacingWindow N) AddCircle.haarAddCircle :=
    (integrable_const (1:ℂ)).indicator Metric.isClosed_closedBall.measurableSet
  rw [momentSpacingWindowWave, AddCircle.fourierCoeff_sum T _ (fun a _ => hf.comp_sub_right a)]
  rw [Finset.sum_apply]
  unfold momentPhaseFourier
  rw [Finset.sum_mul]
  exact sum_congr rfl (fun a _ => fourier_window_translate (momentSpacingWindow N) n a)

end
end Patience.Sharp
