module

public import Shellsort.GapPacking
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Integrating the individual scale windows
The endpoints remain closed. The restricted integral of each nonnegative ramp
is bounded by its integral over the whole activation interval.
-/
open MeasureTheory Set Real
namespace Shellsort

private theorem integral_ramp {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ x in Icc a b, 2*(x-c) = (b-c)^2 - (a-c)^2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (x-c)^2)
  · intro x _
    have H := ((hasDerivAt_id x).sub_const c).pow 2
    convert H using 1
    · ext y; rfl
    · simp
  · exact (by fun_prop : Continuous (fun x : ℝ => 2*(x-c))).intervalIntegrable _ _

/-- Integrating a finite cover by truncated linear ramps. -/
theorem integrated_windows {ι : Type*} [Fintype ι] {a b c₀ : ℝ} (hab : a ≤ b)
    (l u c : ι → ℝ) (hcl : ∀ i, c i ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (hcover : ∀ x ∈ Icc a b, 2*(x-c₀) ≤ ∑ i, (Icc (l i) (u i)).indicator (fun y => 2*(y-c i)) x) :
    (b-c₀)^2-(a-c₀)^2 ≤ ∑ i, ((u i-c i)^2-(l i-c i)^2) := by
  classical
  let F (i : ι) := (Icc (l i) (u i)).indicator (fun y => 2*(y-c i))
  have cont (c : ℝ) : Continuous (fun y : ℝ => 2*(y-c)) := by fun_prop
  have hi (i : ι) : Integrable (F i) := by
    exact (integrable_indicator_iff measurableSet_Icc).2 (cont _).continuousOn.integrableOn_Icc
  have hn (i : ι) (x : ℝ) : 0 ≤ F i x := by
    by_cases hx : x ∈ Icc (l i) (u i)
    · rw [show F i x = 2*(x-c i) from indicator_of_mem hx _]
      linarith [hx.1,hcl i]
    · rw [show F i x = 0 from indicator_of_notMem hx _]
  calc
    _ = ∫ x in Icc a b, 2*(x-c₀) := (integral_ramp hab _).symm
    _ ≤ ∫ x in Icc a b, ∑ i, F i x := by
      apply setIntegral_mono_on (cont _).continuousOn.integrableOn_Icc (integrable_finsetSum _ fun i _ => (hi i).integrableOn) measurableSet_Icc hcover
    _ = ∑ i, ∫ x in Icc a b, F i x := integral_finsetSum _ fun i _ => (hi i).integrableOn
    _ ≤ ∑ i, ∫ x, F i x := by
      apply Finset.sum_le_sum; intro i _
      exact setIntegral_le_integral (hi i) (ae_of_all _ (hn i))
    _ = _ := by
      apply Finset.sum_congr rfl; intro i _
      simp only [F]; rw [integral_indicator measurableSet_Icc, integral_ramp (hlu i)]

/-- The derivative of log² is at most one on [2,∞). -/
theorem log_sq_increment {u : ℝ} (hu : 2 ≤ u) : (log u)^2-(log 2)^2 ≤ u-2 := by
  let f (x : ℝ) := (log x)^2
  have deriv' (x : ℝ) (hx : 0 < x) : HasDerivAt f (2*log x / x) x := by
    convert (Real.hasDerivAt_log hx.ne').pow 2 using 1; simp [div_eq_mul_inv]
  have der (x : ℝ) (hx : x ∈ Icc 2 u) : 0 < x := by linarith [hx.1]
  have H := (convex_Icc (2:ℝ) u).image_sub_le_mul_sub_of_deriv_le
    (f := f) (C := 1) (fun x hx => (deriv' x (der x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (deriv' x (der x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hxp := der x (interior_subset hx)
      rw [(deriv' x hxp).deriv, div_le_iff₀ hxp]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < x/2 by positivity)
      rw [Real.log_div hxp.ne' (by norm_num)] at h1
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])
    2 ⟨le_rfl,hu⟩ u ⟨hu,le_rfl⟩ hu
  simpa [f] using H

end Shellsort
