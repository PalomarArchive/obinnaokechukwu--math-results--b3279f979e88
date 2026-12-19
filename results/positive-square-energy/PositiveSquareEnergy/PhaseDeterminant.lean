module

public import PositiveSquareEnergy.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# The continuous argument of the spectral determinant

For t > 0, the real sum of arctangents is the unique continuous argument
of the determinant of tI + iA tending to zero at infinity. Its principal
value suffices if the determinant stays in the open right half-plane.
-/

namespace PositiveSquareEnergy

open Matrix Unitary Filter Topology Set
open Complex (I)

variable {V : Type*} [DecidableEq V] (A : Matrix V V ℂ)

/-- The matrix tI + iA of §3. -/
noncomputable def phaseMatrix (t : ℝ) : Matrix V V ℂ :=
  (t : ℂ) • (1 : Matrix V V ℂ) + I • A

variable [Fintype V] (hA : A.IsHermitian)

/-- Each indexed eigenvalue supplies one factor, with its multiplicity. -/
theorem det_phaseMatrix_eq_prod (t : ℝ) :
    (phaseMatrix A t).det = ∏ i, ((t : ℂ) + I * (hA.eigenvalues i : ℂ)) := by
  have diagonalization : phaseMatrix A t = conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i => (t : ℂ) + I * (hA.eigenvalues i : ℂ)) := by
    have hd : (diagonal fun i => (t : ℂ) + I * (hA.eigenvalues i : ℂ)) =
        (t : ℂ) • (1 : Matrix V V ℂ) + I • diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hd, map_add, map_smul, map_one, map_smul, ← hA.spectral_theorem]
    rfl
  rw [diagonalization, conjStarAlgAut_apply, Matrix.det_mul_comm, ← Matrix.mul_assoc,
    coe_star_mul_self, Matrix.one_mul, det_diagonal]

include hA in
/-- Every spectral factor has positive real part when t > 0. -/
theorem det_phaseMatrix_ne_zero {t : ℝ} (ht : 0 < t) :
    (phaseMatrix A t).det ≠ 0 := by
  rw [det_phaseMatrix_eq_prod A hA]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  intro h
  exact ht.ne' (by simpa using congrArg Complex.re h)

/-- The right-half-plane argument is uniquely determined by its tangent. -/
theorem arg_eq_arctan_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan hl hu]

/-- The spectral phase supplies a polar representation of the determinant. -/
theorem det_phaseMatrix_eq_norm_mul_exp {t : ℝ} (ht : 0 < t) :
    (phaseMatrix A t).det =
      (‖(phaseMatrix A t).det‖ : ℂ) * Complex.exp ((phase A hA t : ℂ) * I) := by
  rw [det_phaseMatrix_eq_prod A hA, phase, Complex.norm_prod, Complex.ofReal_prod,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ha : ((t : ℂ) + I * (hA.eigenvalues i : ℂ)).arg =
      Real.arctan (hA.eigenvalues i / t) := by
    rw [arg_eq_arctan_of_re_pos _ (by simpa using ht)]
    simp
  rw [← ha, Complex.norm_mul_exp_arg_mul_I]

/-- A continuous real lift on the positive ray is unique after normalization at infinity. -/
theorem eqOn_of_exp_mul_I_eq {θ ψ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (hθ₀ : Tendsto θ atTop (𝓝 0)) (hψ₀ : Tendsto ψ atTop (𝓝 0))
    (he : ∀ t, 0 < t → Complex.exp ((θ t : ℂ) * I) = Complex.exp ((ψ t : ℂ) * I)) :
    EqOn θ ψ (Ioi 0) := by
  let d (t : ℝ) := θ t - ψ t
  have image : d '' Ioi 0 ⊆ range (fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he t ht)
    have hr : θ t = ψ t + (n : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    exact ⟨n, by dsimp [d]; linarith⟩
  have hs : (d '' Ioi 0).Subsingleton := by
    exact (countable_range _).isTotallyDisconnected _ image
      (isPreconnected_Ioi.image d (hθ.sub hψ))
  have hl : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_zero] using hθ₀.sub hψ₀
  intro t ht
  have heq : (fun _ : ℝ => d t) =ᶠ[atTop] d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hs ⟨t, ht, rfl⟩ ⟨x, hx, rfl⟩
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl heq)

/-- The normalized continuous argument of the determinant agrees with the spectral phase. -/
theorem phase_eq_of_continuousOn_arg {θ : ℝ → ℝ} (hc : ContinuousOn θ (Ioi 0))
    (hl : Tendsto θ atTop (𝓝 0))
    (he : ∀ t, 0 < t → (phaseMatrix A t).det =
      (‖(phaseMatrix A t).det‖ : ℂ) * Complex.exp ((θ t : ℂ) * I)) :
    EqOn (phase A hA) θ (Ioi 0) := by
  refine eqOn_of_exp_mul_I_eq (continuousOn_phase A hA) hc (tendsto_phase_atTop A hA) hl ?_
  intro t ht
  have hn : (‖(phaseMatrix A t).det‖ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (det_phaseMatrix_ne_zero A hA ht))
  exact mul_left_cancel₀ hn ((det_phaseMatrix_eq_norm_mul_exp A hA ht).symm.trans (he t ht))

/-- A determinant in the open right half-plane stays on the principal branch. -/
theorem phase_eq_arg_of_re_pos (hre : ∀ t, 0 < t → 0 < (phaseMatrix A t).det.re) :
    EqOn (phase A hA) (fun t => (phaseMatrix A t).det.arg) (Ioi 0) := by
  have hd : Continuous (fun t => (phaseMatrix A t).det) := by
    simp_rw [det_phaseMatrix_eq_prod A hA]
    exact continuous_finsetProd Finset.univ fun _ _ => Complex.continuous_ofReal.add continuous_const
  refine phase_eq_of_continuousOn_arg A hA ?_ ?_ ?_
  · intro t ht
    exact (Complex.continuousAt_arg (Or.inl (hre t ht))).comp_continuousWithinAt
      (f := fun t => (phaseMatrix A t).det) hd.continuousWithinAt
  · have hlim := tendsto_phase_atTop A hA
    apply hlim.congr'
    have hsmall := hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with t ht hs
    symm
    rw [det_phaseMatrix_eq_norm_mul_exp A hA ht,
      Complex.arg_real_mul _ (norm_pos_iff.mpr (det_phaseMatrix_ne_zero A hA ht)),
      Complex.arg_exp_mul_I, toIocMod_eq_self, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact Ioo_subset_Ioc_self hs
  · exact fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm

variable (c : V → Fin 2) (hc : ∀ i j, A i j ≠ 0 → c i ≠ c j)

include hc in
/-- Spectral symmetry cancels the odd arctangent sum for bipartite support. -/
theorem phase_eq_zero_of_bipartite (t : ℝ) :
    phase A hA t = 0 := by
  have roots : A.charpoly.roots =
      Finset.univ.val.map (fun i => -(hA.eigenvalues i : ℂ)) := by
    rw [← charpoly_neg_eq_of_bipartite A c hc]
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_neg, conjStarAlgAut_apply, charpoly_mul_comm,
        ← Matrix.mul_assoc, coe_star_mul_self, Matrix.one_mul, diagonal_neg, charpoly_diagonal]
    rw [Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have hp : phase A hA t = -phase A hA t := by
    rw [hA.roots_charpoly_eq_eigenvalues] at roots
    have hs := congrArg (fun s : Multiset ℂ => (s.map fun z => Real.arctan (z.re / t)).sum) roots
    simpa [phase, Function.comp_def, neg_div] using hs
  linarith

include hA hc in
/-- The bipartite determinant factor in §3 is real and strictly positive. -/
theorem det_phaseMatrix_pos_of_bipartite {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (phaseMatrix A t).det = (r : ℂ) := by
  refine ⟨‖(phaseMatrix A t).det‖, norm_pos_iff.mpr (det_phaseMatrix_ne_zero A hA ht), ?_⟩
  conv_lhs => rw [det_phaseMatrix_eq_norm_mul_exp A hA ht, phase_eq_zero_of_bipartite A hA c hc]
  simp

end PositiveSquareEnergy
