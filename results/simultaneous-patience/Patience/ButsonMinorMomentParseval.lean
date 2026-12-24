module
public import Patience.ButsonAnalyticArcs

/-! Drappeau–Shao Lemma 6.3 in degree one, on the actual friable wave. -/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory Set
open scoped Interval ComplexConjugate
noncomputable section

private theorem waveChar_add (t u : ℝ) :
    smoothCircleChar (t+u) = smoothCircleChar t * smoothCircleChar u := by
  simp only [smoothCircleChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem waveChar_conj (t : ℝ) :
    conj (smoothCircleChar t) = smoothCircleChar (-t) := by
  simp only [smoothCircleChar, ← Complex.exp_conj, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

private theorem smoothCircle_norm_sq_expand (N : ℕ) (y θ : ℝ) :
    ((‖smoothCircleWave N y θ‖^2 : ℝ) : ℂ) =
      ∑ z ∈ friables N y ×ˢ friables N y,
        smoothCircleChar (↑((z.2 : ℤ) - z.1)*θ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [smoothCircleWave, map_sum, sum_mul, mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [waveChar_conj, ← waveChar_add]
  congr 1
  push_cast
  ring

/-- Exact second moment of the genuine degree-one friable exponential sum. -/
theorem smoothCircleWave_integral_norm_sq (N : ℕ) (y : ℝ) :
    (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^2) = (friables N y).card := by
  classical
  have he : (∫ θ : ℝ in (0:ℝ)..1, ((‖smoothCircleWave N y θ‖^2 : ℝ) : ℂ)) =
      ((friables N y).card : ℂ) := by
    simp only [smoothCircle_norm_sq_expand]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [smoothCircleChar_integer_integral, sub_eq_zero, Nat.cast_inj,
        Finset.sum_product]
      simp
    · intro z _
      apply Continuous.intervalIntegrable
      unfold smoothCircleChar
      fun_prop
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one] at he
  simp only [← restrict_Ico_eq_restrict_Ioc] at he
  exact_mod_cast he

/-- Degree-one specialization of the source's coarse moment bound. -/
theorem smoothCircleWave_integral_norm_sq_le (N : ℕ) (y : ℝ) :
    (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^2) ≤ (N:ℝ) := by
  rw [smoothCircleWave_integral_norm_sq]
  classical
  have hs : friables N y ⊆ Finset.Icc 1 N := by
    intro a ha
    have hm := Finset.mem_filter.mp ha
    exact Finset.mem_Icc.mpr ⟨hm.2.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact_mod_cast hc

end
end Patience.Sharp
