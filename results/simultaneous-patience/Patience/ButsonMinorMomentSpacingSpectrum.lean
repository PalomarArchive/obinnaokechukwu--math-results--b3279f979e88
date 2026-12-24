module
public import Patience.ButsonMinorMomentSpacingKernel
public import Patience.ButsonMinorMomentDivisorSigned

/-! Fourier coefficient moments of Harper's actual rational-spacing
kernel, from Bourgain's divisor bound. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The actual Fourier coefficient power sum at positive frequencies
has the uniform truncated-divisor bound with no restriction on Q. -/
theorem momentSpacingKernel_positive_spectrum {B : ℕ} (hB : 0<B) {η : ℝ} (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ (Q Y : ℕ), 0<Q →
      ∀ {X Δ : ℝ}, 0<X → 0≤Δ → Δ≤1/2 →
      (∑ n∈Icc 1 Y, ‖AddCircle.fourierCoeff (momentSpacingKernel Q X Δ) (n:ℤ)‖^B)
        ≤ K*(Y:ℝ)*(Q:ℝ)^η*(2*Real.log (1+X*Δ)/X)^B := by
  obtain ⟨K,hK,h⟩ := momentDivisors_power_bound hB hη
  refine ⟨K,hK,?_⟩
  intro Q Y hQ X Δ hX hΔ hhalf
  let L := 2*Real.log (1+X*Δ)/X
  have hL : 0≤L := by
    dsimp [L]
    have hlog : 0≤Real.log (1+X*Δ) := Real.log_nonneg (by nlinarith [mul_nonneg hX.le hΔ])
    positivity
  calc
    _ ≤ ∑ n∈Icc 1 Y, ((momentDivisors Q n).card:ℝ)^B * L^B := by
      refine sum_le_sum (fun n _ => ?_)
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [Int.natAbs_natCast, L] using norm_fourierCoeff_momentSpacingKernel_le hX hΔ hhalf Q (n:ℤ)
    _ = (∑ n∈Icc 1 Y, ((momentDivisors Q n).card:ℝ)^B)*L^B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h Q Y hQ) (pow_nonneg hL _)

/-- The signed version, including zero when the frequency scale
dominates the zero term Q^B. -/
theorem momentSpacingKernel_signed_spectrum {B : ℕ} (hB : 0<B) {η : ℝ} (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ (Q Y : ℕ), 0<Q → Q^B≤Y →
      ∀ {X Δ : ℝ}, 0<X → 0≤Δ → Δ≤1/2 →
      (∑ n∈Icc (-(Y:ℤ)) (Y:ℤ), ‖AddCircle.fourierCoeff (momentSpacingKernel Q X Δ) n‖^B)
        ≤ K*(Y:ℝ)*(Q:ℝ)^η*(2*Real.log (1+X*Δ)/X)^B := by
  obtain ⟨K,hK,h⟩ := momentDivisors_signed_power_bound hB hη
  refine ⟨K,hK,?_⟩
  intro Q Y hQ hQY X Δ hX hΔ hhalf
  let L := 2*Real.log (1+X*Δ)/X
  have hL : 0≤L := by
    dsimp [L]
    have hlog : 0≤Real.log (1+X*Δ) := Real.log_nonneg (by nlinarith [mul_nonneg hX.le hΔ])
    positivity
  calc
    _ ≤ ∑ n∈Icc (-(Y:ℤ)) (Y:ℤ), ((momentDivisors Q n.natAbs).card:ℝ)^B * L^B := by
      refine sum_le_sum (fun n _ => ?_)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_momentSpacingKernel_le hX hΔ hhalf Q n) _
    _ = (∑ n∈Icc (-(Y:ℤ)) (Y:ℤ), ((momentDivisors Q n.natAbs).card:ℝ)^B)*L^B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h Q Y hQ hQY) (pow_nonneg hL _)

end
end Patience.Sharp
