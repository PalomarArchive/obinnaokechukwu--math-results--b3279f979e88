module
public import Patience.ButsonAnalyticSaddleRange
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The actual prime-square mass for the log-free mean square

An elementary Chebyshev upper bound and the exact existing Abel formula
suffice for the absolute-constant version of the source prime diagonal. -/

@[expose] public section
namespace Patience.Sharp
open Real Finset Set MeasureTheory
open scoped Chebyshev Interval
noncomputable section

/-- The actual upper prime diagonal, not a bound over all integers. -/
theorem smoothGallagher_prime_log_square_mass {y : ℝ} (hy : 2≤y) :
    (∑ p∈saddlePrimes y, (Real.log (p:ℝ))^2/(p:ℝ))≤
      Real.log 4*(Real.log y)*(1+Real.log y) := by
  have hy₀ : 0<y := by linarith
  have hlogy := Real.log_nonneg (by linarith : 1≤y)
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  have hcl : ContinuousOn (fun t : ℝ => t⁻¹) [[(2:ℝ),y]] := by
    rw [uIcc_of_le hy]
    exact continuousOn_id.inv₀ (fun t ht => by change t≠0; linarith [ht.1])
  have hcl₂ : ContinuousOn (fun t : ℝ => t^(-2:ℝ)) [[(2:ℝ),y]] := by
    rw [uIcc_of_le hy]
    exact continuousOn_id.rpow_const (fun t ht => .inl (by change t≠0; linarith [ht.1]))
  have hi₁ : IntervalIntegrable (fun t : ℝ => t^(-2:ℝ)*θ t) volume 2 y :=
    Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul hcl₂
  have hi₂ : IntervalIntegrable (fun t : ℝ => log 4*t⁻¹) volume 2 y :=
    hcl.intervalIntegrable.const_mul _
  have hIt := intervalIntegral.integral_mono_on hy hi₁ hi₂ (fun t ht => by
    have ht₀ : 0<t := by linarith [ht.1]
    calc
      _ ≤ t^(-2:ℝ)*(Real.log 4*t) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht₀.le) (by positivity)
      _ = _ := by
        rw [show (-2:ℝ)= -(2:ℕ) by norm_num,Real.rpow_neg ht₀.le,Real.rpow_natCast]
        field_simp)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (by norm_num) hy₀,
    Real.log_div hy₀.ne' (by norm_num : (2:ℝ)≠0)] at hIt
  have hyθ : y⁻¹*θ y≤Real.log 4 := by
    calc
      _ ≤ y⁻¹*(Real.log 4*y) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hy₀.le) (by positivity)
      _ = _ := by field_simp
  have hA := saddleWeightedPrimeSum_partialSummation (a:=1) hy
  norm_num [Real.rpow_neg_one] at hA
  have hEi : (∫ t : ℝ in (2:ℝ)..y, (t^2)⁻¹*θ t) =
      ∫ t : ℝ in (2:ℝ)..y, t^(-2:ℝ)*θ t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy] at ht
    have ht₀ : 0<t := by linarith [ht.1]
    change (t^2)⁻¹*θ t=t^(-2:ℝ)*θ t
    rw [show (-2:ℝ)= -(2:ℕ) by norm_num,Real.rpow_neg ht₀.le,Real.rpow_natCast]
  have hMass : (∑ p ∈ saddlePrimes y, (p:ℝ)⁻¹*Real.log (p:ℝ))≤
      Real.log 4*(1+Real.log y) := by
    rw [hA,hEi]
    nlinarith only [hyθ,hIt,mul_nonneg h4 (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  calc
    _ ≤ ∑ p∈saddlePrimes y, Real.log y*((p:ℝ)⁻¹*Real.log (p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpP,hpy⟩ := mem_saddlePrimes.mp hp
      have hp₀ : (0:ℝ)<p := by exact_mod_cast hpP.pos
      have hLp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
      have h := mul_le_mul_of_nonneg_right (Real.log_le_log hp₀ hpy)
        (show 0≤(p:ℝ)⁻¹*Real.log (p:ℝ) by positivity)
      simpa only [pow_two,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hMass hlogy).trans_eq (by ring)

end
end Patience.Sharp
end
