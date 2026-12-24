module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The precise finite Blaschke factor geometry of Montgomery–Vaughan
Lemma 6.3: boundary modulus and reflected-pole separation. -/

@[expose] public section
namespace Patience.Sharp
open Complex
noncomputable section

/-- The numerator of the reciprocal Blaschke factor has norm
`R * ‖z-w‖` on the circle of radius `R`. -/
theorem source_blaschke_boundary_norm {R : ℝ} (hR : 0≤R) {z w : ℂ} (hz : ‖z‖=R) :
    ‖(R:ℂ)^2-z*(star w)‖=R*‖z-w‖ := by
  have hN : z.re^2+z.im^2=R^2 := by
    simpa only [Complex.normSq_apply,pow_two,hz] using Complex.normSq_eq_norm_sq z
  have hSq : Complex.normSq ((R:ℂ)^2-z*(star w)) = R^2*Complex.normSq (z-w) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← Complex.ofReal_pow,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.star_def]
    linear_combination ((w.re^2+w.im^2)-R^2)*hN
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← mul_pow] at hSq
  nlinarith [norm_nonneg ((R:ℂ)^2-z*(star w)),mul_nonneg hR (norm_nonneg (z-w))]

/-- In Lemma 6.3 the reflected pole lies outside the larger disk. -/
theorem source_blaschke_reflection_norm_ge {R : ℝ} (hR : 0≤R)
    {w : ℂ} (hw0 : w≠0) (hw : ‖w‖≤R) :
    R≤‖(R:ℂ)^2/(star w)‖ := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR,norm_star]
  exact (le_div_iff₀ (norm_pos_iff.mpr hw0)).2 (by nlinarith [mul_le_mul_of_nonneg_left hw hR])

/-- Each reciprocal reflected-pole term in the inner disk contributes
at most `1 / (R-r)`, as in the literal zero-sum remainder. -/
theorem source_blaschke_reflection_inv_norm_le {R r : ℝ} (hR : 0≤R) (hr : r<R)
    {z w : ℂ} (hz : ‖z‖≤r) (hw0 : w≠0) (hw : ‖w‖≤R) :
    ‖(z-(R:ℂ)^2/(star w))⁻¹‖≤(R-r)⁻¹ := by
  rw [norm_inv]
  have h := source_blaschke_reflection_norm_ge hR hw0 hw
  apply inv_anti₀ (by linarith)
  rw [norm_sub_rev]
  linarith [norm_sub_norm_le ((R:ℂ)^2/(star w)) z]

end
end Patience.Sharp
end
