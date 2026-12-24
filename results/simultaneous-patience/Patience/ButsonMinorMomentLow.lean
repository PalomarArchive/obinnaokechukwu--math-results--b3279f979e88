module
public import Patience.ButsonMinorMomentParseval

/-! The low-value region in Drappeau–Shao §6.2, specialized to degree one
and the 29/10 moment. Exact orthogonality replaces the coarser L² bound. -/

@[expose] public section
namespace Patience.Sharp
open MeasureTheory Set Real
noncomputable section

/-- The actual part of the unit circle where the friable wave is small. -/
def smoothMomentLow (N : ℕ) (y γ : ℝ) : Set ℝ :=
  Ico 0 1 ∩ {θ | ‖smoothCircleWave N y θ‖ ≤ γ * (friables N y).card}

theorem measurableSet_smoothMomentLow (N : ℕ) (y γ : ℝ) :
    MeasurableSet (smoothMomentLow N y γ) :=
  measurableSet_Ico.inter (measurableSet_le (continuous_smoothCircleWave N y).norm.measurable
    measurable_const)

/-- The source's low-value Hölder power split with exact L². This bound
requires no analytic density or large-value estimates. -/
theorem smoothMomentLow_integral_le (N : ℕ) (y γ : ℝ) (hγ : 0≤γ) :
    (∫ θ in smoothMomentLow N y γ, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
      γ^((9:ℝ)/10) * ((friables N y).card : ℝ)^((19:ℝ)/10) := by
  let f : ℝ → ℝ := fun θ => ‖smoothCircleWave N y θ‖
  let P : ℝ := (friables N y).card
  let S := smoothMomentLow N y γ
  have hc : Continuous f := (continuous_smoothCircleWave N y).norm
  have hp : 0≤P := Nat.cast_nonneg _
  have hS : S ⊆ Ico (0:ℝ) 1 := inter_subset_left
  have hi : IntegrableOn (fun θ => f θ ^ (2:ℕ)) (Ico (0:ℝ) 1) :=
    ((hc.pow 2).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  change (∫ θ in S, f θ^((29:ℝ)/10)) ≤ _
  calc
    _ ≤ ∫ θ in S, (γ*P)^((9:ℝ)/10) * f θ^2 := by
      refine setIntegral_mono_on ?_ ((hi.mono_set hS).const_mul _) (measurableSet_smoothMomentLow ..) ?_
      · exact ((hc.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn.integrableOn_Icc).mono_set
          (hS.trans Ico_subset_Icc_self)
      · intro θ ht
        have hn : 0≤f θ := norm_nonneg _
        have he : f θ^((29:ℝ)/10) = f θ^((9:ℝ)/10)*f θ^2 := by
          rw [← Real.rpow_natCast (f θ) 2, ← Real.rpow_add_of_nonneg hn
            (by norm_num : (0:ℝ)≤9/10) (by norm_num : (0:ℝ)≤(2:ℕ)),
            show (9:ℝ)/10+↑(2:ℕ)=29/10 by norm_num]
        rw [he]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn ht.2 (by norm_num)) (sq_nonneg _)
    _ = (γ*P)^((9:ℝ)/10) * ∫ θ in S, f θ^2 := integral_const_mul _ _
    _ ≤ (γ*P)^((9:ℝ)/10) * ∫ θ in Ico (0:ℝ) 1, f θ^2 :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hS))
        (Real.rpow_nonneg (mul_nonneg hγ hp) _)
    _ = γ^((9:ℝ)/10) * P^((19:ℝ)/10) := by
      change _ * (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^2) = _
      rw [smoothCircleWave_integral_norm_sq]
      change (γ*P)^((9:ℝ)/10) * P = _
      have he := (Real.rpow_add_of_nonneg hp
        (by norm_num : (0:ℝ)≤9/10) (by norm_num : (0:ℝ)≤1)).symm
      simp only [Real.rpow_one, show (9:ℝ)/10+1=19/10 by norm_num] at he
      rw [Real.mul_rpow hγ hp, mul_assoc, he]

/-- Exact density strength sufficient for the normalized low-value part of
Theorem 2.3 in this specialization. The inequality is stated explicitly:
it is not inferred from the known saddle range. -/
theorem smoothMomentLow_source_scale_of_density (N : ℕ) (y γ : ℝ) (hN : 0<N) (hγ : 0≤γ)
    (hdensity : (N:ℝ)*γ^((9:ℝ)/10) ≤ (friables N y).card) :
    (∫ θ in smoothMomentLow N y γ, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
      ((friables N y).card : ℝ)^((29:ℝ)/10) / N := by
  let P : ℝ := (friables N y).card
  have hp : 0≤P := Nat.cast_nonneg _
  refine (smoothMomentLow_integral_le N y γ hγ).trans ?_
  apply (le_div_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).mpr
  change γ^((9:ℝ)/10) * P^((19:ℝ)/10) * (N:ℝ) ≤ P^((29:ℝ)/10)
  calc
    _ = ((N:ℝ)*γ^((9:ℝ)/10))*P^((19:ℝ)/10) := by ring
    _ ≤ P*P^((19:ℝ)/10) := mul_le_mul_of_nonneg_right hdensity (Real.rpow_nonneg hp _)
    _ = _ := by
      simpa only [Real.rpow_one, show (1:ℝ)+19/10=29/10 by norm_num] using
        (Real.rpow_add_of_nonneg hp
          (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤19/10)).symm

end
end Patience.Sharp
