module

public import PositiveSquareEnergy.Spectral
public import PositiveSquareEnergy.Mass
public import PositiveSquareEnergy.PhaseIntegral

@[expose] public section

/-!
# The phase formula for a realization

The sum of arctangents in §3 counts eigenvalues with multiplicity and has no
reduction modulo 2π. The scalar integral gives the signed energy difference.
Combining this with the entry mass identity yields `eq:phase`.
-/

namespace PositiveSquareEnergy

open MeasureTheory Set Real Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) (hA : A.IsHermitian)

/-- The phase Θ in §3, evaluated on the positive ray. -/
noncomputable def phase (t : ℝ) : ℝ := ∑ i, arctan (hA.eigenvalues i / t)

theorem continuousOn_phase : ContinuousOn (phase A hA) (Ioi 0) := by
  refine continuousOn_finsetSum (f := fun i t => arctan (hA.eigenvalues i / t))
    Finset.univ fun i _ => ?_
  exact continuous_arctan.comp_continuousOn
    (continuousOn_const.div continuousOn_id (fun _ ht => ne_of_gt ht))

theorem tendsto_phase_atTop : Tendsto (phase A hA) atTop (𝓝 0) := by
  have term (i : V) : Tendsto (fun t => arctan (hA.eigenvalues i / t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => hA.eigenvalues i / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [arctan_zero, Function.comp_def] using (continuous_arctan.tendsto 0).comp h
  unfold phase
  simpa using tendsto_finsetSum Finset.univ (fun i _ => term i)

/-- The eigenvalue sum vanishes before the scalar corrections are cancelled. -/
theorem sum_eigenvalues_eq_zero (ht : A.trace = 0) : ∑ i, hA.eigenvalues i = 0 := by
  rw [hA.trace_eq_sum_eigenvalues] at ht
  simpa using congrArg Complex.re ht

/-- The signed square sum in the proof of `lem:phase`. -/
theorem sum_eigenvalues_mul_abs :
    ∑ i, hA.eigenvalues i * |hA.eigenvalues i| = positiveEnergy A hA - negativeEnergy A hA := by
  rw [positiveEnergy, negativeEnergy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
  · simp [abs_of_neg h, h, h.not_gt, pow_two]
  · simp [h]
  · simp [abs_of_pos h, h, h.not_gt, pow_two]

theorem integrableOn_mul_phase (ht : A.trace = 0) :
    IntegrableOn (fun t => t * phase A hA t) (Ioi 0) :=
  integrableOn_phase_sum hA.eigenvalues (sum_eigenvalues_eq_zero A hA ht)

/-- The integral of the weighted phase of any trace-zero Hermitian matrix. -/
theorem integral_mul_phase (ht : A.trace = 0) :
    (∫ t in Ioi (0 : ℝ), t * phase A hA t) =
      -π / 4 * (positiveEnergy A hA - negativeEnergy A hA) := by
  rw [← sum_eigenvalues_mul_abs A hA]
  exact integral_phase_sum hA.eigenvalues (sum_eigenvalues_eq_zero A hA ht)

namespace Realization

variable {G : SimpleGraph V} (R : Realization G)

omit [Fintype V] [DecidableEq V] in
theorem trace_eq_zero : R.matrix.trace = 0 := by
  simp [Matrix.trace, R.zero_diag]

/-- Each base or attachment edge occurs in both orientations. -/
theorem energy_sum :
    positiveEnergy R.matrix R.hermitian + negativeEnergy R.matrix R.hermitian =
      2 * (R.baseWeight + R.attachmentWeight) := by
  rw [energy_sum_eq_sum_norm_sq, R.sum_matrix_norm_sq]

omit [Fintype V] [DecidableEq V] in
theorem integrableOn_mul_phase :
    IntegrableOn (fun t => t * phase R.matrix R.hermitian t) (Ioi 0) :=
  PositiveSquareEnergy.integrableOn_mul_phase R.matrix R.hermitian R.trace_eq_zero

/-- Lemma `lem:phase`, equation `eq:phase`, for every realization of an arbitrary base. -/
theorem cost_eq_baseWeight_sub_integral :
    R.cost = R.baseWeight - 2 / π * ∫ t in Ioi (0 : ℝ), t * phase R.matrix R.hermitian t := by
  rw [cost, integral_mul_phase _ _ R.trace_eq_zero, ← mul_assoc]
  have hπ : 2 / π * (-π / 4) = -(1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [hπ]
  linarith [R.energy_sum]

end Realization

end PositiveSquareEnergy
