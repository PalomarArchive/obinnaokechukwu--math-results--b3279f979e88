module

public import PositiveSquareEnergy.CutDeterminant
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The normalized change of phase after copying an interior

In `lem:copies` the quotient of the two phase determinants avoids the
nonpositive real axis. This fixes the continuous arguments on the entire
positive ray and gives the one-sided bound in `eq:cutphase`.
-/

namespace PositiveSquareEnergy

open Matrix Set Filter
open Complex (I)
open scoped Topology

private theorem arctan_sub_le {x y : ℝ} (h : x ≤ y) :
    Real.arctan y - Real.arctan x ≤ y - x := by
  have hnorm : ∀ v ∈ Ico x y, ‖1 / (1 + v ^ 2)‖ ≤ (1 : ℝ) := by
    intro v _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg v]
  have hle := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v _ => (Real.hasDerivAt_arctan v).hasDerivWithinAt) hnorm y (right_mem_Icc.mpr h)
  rw [one_mul, Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-- The one-sided argument change for two scalars with the same positive real part. -/
theorem arg_sub_arg_re_le (q z : ℂ) {t : ℝ} (ht : 0 < t) (hq : t ≤ q.re) (hz : 0 ≤ z.re) :
    (q + z).arg - (q + (z.re : ℂ)).arg ≤ max z.im 0 / (t + z.re) := by
  have hp := add_pos_of_pos_of_nonneg (ht.trans_le hq) hz
  rw [arg_eq_arctan_of_re_pos _ (by simpa using hp),
    arg_eq_arctan_of_re_pos _ (by simpa using hp)]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, add_zero]
  rcases le_total z.im 0 with h | h
  · rw [max_eq_right h, zero_div, sub_nonpos]
    apply Real.arctan_strictMono.monotone
    exact div_le_div_of_nonneg_right (add_le_of_nonpos_right h) hp.le
  · rw [max_eq_left h]
    refine (arctan_sub_le (div_le_div_of_nonneg_right (le_add_of_nonneg_right h) hp.le)).trans ?_
    rw [← sub_div, add_sub_cancel_left]
    exact div_le_div_of_nonneg_left h (by positivity) (add_le_add_left hq _)

private theorem arg_div_right_half_plane (x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    (x / y).arg = x.arg - y.arg ∧ (x / y).arg < Real.pi := by
  obtain ⟨hxl, hxu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  obtain ⟨hyl, hyu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  have hy' : y ≠ 0 := by intro e; simp [e] at hy
  have hx' : x ≠ 0 := by intro e; simp [e] at hx
  have hinv : (y⁻¹).arg = -y.arg := by
    rw [Complex.arg_inv, ite_eq_right (show y.arg ≠ Real.pi by linarith [Real.pi_pos])]
  rw [div_eq_mul_inv, Complex.arg_mul hx' (inv_ne_zero hy') ?_, hinv]
  · exact ⟨by ring, by linarith⟩
  · rw [hinv]
    exact ⟨by linarith, by linarith⟩

private theorem continuous_det_phaseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℂ) (hL : L.IsHermitian) :
    Continuous (fun t => (phaseMatrix L t).det) := by
  simp_rw [det_phaseMatrix_eq_prod L hL]
  exact continuous_finsetProd Finset.univ fun _ _ => Complex.continuous_ofReal.add continuous_const

private theorem det_phaseMatrix_reindex {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (L : Matrix V V ℂ) (e : W ≃ V) (t : ℝ) :
    (phaseMatrix L t).det = (phaseMatrix (L.submatrix e e) t).det := by
  rw [← Matrix.det_submatrix_equiv_self e (phaseMatrix L t)]
  congr 1
  ext i j
  simp [phaseMatrix, Matrix.one_apply]

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (L : Matrix V V ℂ) (hL : L.IsHermitian) (L' : Matrix W W ℂ) (hL' : L'.IsHermitian)

/-- The principal argument of a quotient in the slit plane gives the normalized difference. -/
theorem phase_sub_phase_eq_arg_of_slitPlane
    (h : ∀ t, 0 < t → (phaseMatrix L t).det / (phaseMatrix L' t).det ∈ Complex.slitPlane)
    {t : ℝ} (ht : 0 < t) :
    phase L hL t - phase L' hL' t =
      ((phaseMatrix L t).det / (phaseMatrix L' t).det).arg := by
  let θ x := phase L hL x - phase L' hL' x
  let D x := (phaseMatrix L x).det / (phaseMatrix L' x).det
  have hp (x : ℝ) (hx : 0 < x) : D x = (‖D x‖ : ℂ) * Complex.exp ((θ x : ℂ) * I) := by
    dsimp only [D, θ]
    rw [norm_div, Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      div_mul_div_comm, ← det_phaseMatrix_eq_norm_mul_exp L hL hx,
      ← det_phaseMatrix_eq_norm_mul_exp L' hL' hx]
  have hn (x : ℝ) (hx : 0 < x) : D x ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp (h x hx)).2
  have hd : ContinuousOn D (Ioi 0) :=
    (continuous_det_phaseMatrix L hL).continuousOn.div
      (continuous_det_phaseMatrix L' hL').continuousOn fun _ hx => det_phaseMatrix_ne_zero L' hL' hx
  have harg : ContinuousOn (fun x => (D x).arg) (Ioi 0) :=
    Complex.continuousOn_arg.comp hd (fun x hx => h x hx)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa only [sub_zero] using (tendsto_phase_atTop L hL).sub (tendsto_phase_atTop L' hL')
  have hlim : Tendsto (fun x => (D x).arg) atTop (𝓝 0) := by
    apply hθ.congr'
    have hsmall := hθ.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with x hx hs
    symm
    rw [hp x hx, Complex.arg_real_mul _ (norm_pos_iff.mpr (hn x hx)),
      Complex.arg_exp_mul_I, toIocMod_eq_self, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact Ioo_subset_Ioc_self hs
  have he (x : ℝ) (hx : 0 < x) :
      Complex.exp ((θ x : ℂ) * I) = Complex.exp (((D x).arg : ℂ) * I) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x hx)))
    rw [← hp x hx, Complex.norm_mul_exp_arg_mul_I]
  exact eqOn_of_exp_mul_I_eq ((continuousOn_phase L hL).sub (continuousOn_phase L' hL'))
    harg hθ hlim he ht

variable {U J : Type*} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
  (A : Matrix U U ℂ) (hA : A.IsHermitian) (r : U) (hr : A r r = 0)
  (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ) (c : J → Fin 2)
  (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j)
  (e : U ⊕ J ≃ V) (he : L.submatrix e e = joinedMatrix A r C b)
  (e' : U ⊕ (J ⊕ J) ≃ W)
  (he' : L'.submatrix e' e' = joinedMatrix A r (copyInterior C) (copyColumn c b))

include hA hr hC hc he he'

/-- Eliminate the same exterior in both matrices and use the normalized argument. -/
theorem phase_sub_phase_copies_eq {t : ℝ} (ht : 0 < t) :
    phase L hL t - phase L' hL' t =
      (commonRootDiagonal A r t + rootIncrement C b t).arg -
        (commonRootDiagonal A r t + ((rootIncrement C b t).re : ℂ)).arg := by
  have ha (x : ℝ) (hx : 0 < x) :
      ((phaseMatrix L x).det / (phaseMatrix L' x).det).arg =
        (commonRootDiagonal A r x + rootIncrement C b x).arg -
          (commonRootDiagonal A r x + ((rootIncrement C b x).re : ℂ)).arg ∧
      ((phaseMatrix L x).det / (phaseMatrix L' x).det).arg < Real.pi := by
    rw [det_phaseMatrix_reindex L e x, he, det_phaseMatrix_reindex L' e' x, he']
    obtain ⟨s, hs, hdet⟩ := det_joinedMatrix_div_copies A hA r hr C hC b c hc hx
    rw [hdet, Complex.arg_real_mul _ hs]
    have hq := hx.trans_le (le_commonRootDiagonal_re A hA r hx)
    have hz := rootIncrement_re_nonneg C hC b hx
    exact arg_div_right_half_plane _ _ (add_pos_of_pos_of_nonneg hq hz)
      (by simpa using add_pos_of_pos_of_nonneg hq hz)
  have hsl (x : ℝ) (hx : 0 < x) :
      (phaseMatrix L x).det / (phaseMatrix L' x).det ∈ Complex.slitPlane := by
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨(ha x hx).2.ne,
      div_ne_zero (det_phaseMatrix_ne_zero L hL hx) (det_phaseMatrix_ne_zero L' hL' hx)⟩
  exact (phase_sub_phase_eq_arg_of_slitPlane L hL L' hL' hsl ht).trans (ha t ht).1

/-- The bound of `eq:cutphase` for the original and copied matrices. -/
theorem phase_sub_phase_copies_le {t : ℝ} (ht : 0 < t) :
    phase L hL t - phase L' hL' t ≤
      max (rootIncrement C b t).im 0 / (t + (rootIncrement C b t).re) := by
  rw [phase_sub_phase_copies_eq L hL L' hL' A hA r hr C hC b c hc e he e' he' ht]
  exact arg_sub_arg_re_le _ _ ht (le_commonRootDiagonal_re A hA r ht)
    (rootIncrement_re_nonneg C hC b ht)

end PositiveSquareEnergy
