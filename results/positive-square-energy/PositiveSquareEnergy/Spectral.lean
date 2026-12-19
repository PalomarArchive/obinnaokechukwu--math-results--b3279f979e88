module

public import PositiveSquareEnergy.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

/-!
# Spectral sums and bipartite symmetry

Negating a matrix exchanges the two signs of its spectrum (§1). The trace identity
in the proof of `lem:phase` counts each ordered entry once. For a bipartite weighting,
conjugation by a diagonal sign matrix identifies the two energies (§2).
-/

namespace PositiveSquareEnergy

open Matrix Unitary

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : Matrix V V ℂ) (hA : A.IsHermitian)

/-- Negation exchanges the two energies, even though it can reorder the eigenvalues. -/
theorem negativeEnergy_eq_positiveEnergy_neg :
    negativeEnergy A hA = positiveEnergy (-A) hA.neg := by
  have roots : (-A).charpoly.roots =
      Finset.univ.val.map (fun i => -(hA.eigenvalues i : ℂ)) := by
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_neg, conjStarAlgAut_apply, charpoly_mul_comm,
        ← Matrix.mul_assoc, coe_star_mul_self, one_mul, diagonal_neg, charpoly_diagonal]
    rw [Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  rw [hA.neg.roots_charpoly_eq_eigenvalues] at roots
  have mass := congrArg (fun s : Multiset ℂ =>
    (s.map fun z => if 0 < z.re then z.re ^ 2 else 0).sum) roots
  simpa [positiveEnergy, negativeEnergy, Function.comp_def] using mass.symm

/-- Splitting the sum of eigenvalue squares by sign gives the trace of the square. -/
theorem energy_sum_eq_trace_sq :
    positiveEnergy A hA + negativeEnergy A hA = (A ^ 2).trace.re := by
  have htrace : (A ^ 2).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    simp [← Complex.ofReal_pow]
  rw [htrace, positiveEnergy, negativeEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

include hA in
/-- Hermitian symmetry turns the trace of the square into the squared Frobenius norm. -/
theorem trace_sq_eq_sum_norm_sq :
    (A ^ 2).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [pow_two, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj']
  simp [← Complex.ofReal_pow]

/-- The total energy equals the ordered entry mass in the proof of `lem:phase`. -/
theorem energy_sum_eq_sum_norm_sq :
    positiveEnergy A hA + negativeEnergy A hA = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [energy_sum_eq_trace_sq, trace_sq_eq_sum_norm_sq A hA]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For ordinary adjacency every unordered edge contributes twice to the total. -/
theorem graph_energy_sum :
    graphPositiveEnergy G + graphNegativeEnergy G = 2 * (G.edgeFinset.card : ℝ) := by
  rw [graphPositiveEnergy, graphNegativeEnergy, energy_sum_eq_trace_sq, pow_two, Matrix.trace]
  simp only [Complex.re_sum, diag_apply, G.adjMatrix_mul_self_apply_self, Complex.natCast_re]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

section Bipartite

variable (c : V → Fin 2) (hc : ∀ i j, A i j ≠ 0 → c i ≠ c j)
include hc

/-- Separating nonzero entries by two colours makes the spectrum symmetric with multiplicity. -/
theorem charpoly_neg_eq_of_bipartite : (-A).charpoly = A.charpoly := by
  let d (i : V) : ℂ := if c i = 0 then 1 else -1
  let D := Matrix.diagonal d
  have hD : D * D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : c i = 0 <;> simp [d, hi]
  have hconj : D * A * D = -A := by
    ext i j
    simp only [D, mul_diagonal, diagonal_mul]
    by_cases h : A i j = 0
    · simp [h]
    have hne := hc i j h
    by_cases hi : c i = 0
    · have hj : c j ≠ 0 := by omega
      simp [d, hi, hj]
    · have hj : c j = 0 := by omega
      simp [d, hi, hj]
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD, one_mul]

/-- A two-colouring makes the positive and negative energy sums equal. -/
theorem positiveEnergy_eq_negativeEnergy_of_bipartite :
    positiveEnergy A hA = negativeEnergy A hA := by
  have heig := (hA.neg.eigenvalues_eq_eigenvalues_iff hA).2 (charpoly_neg_eq_of_bipartite A c hc)
  rw [negativeEnergy_eq_positiveEnergy_neg]
  simp only [positiveEnergy, heig]

/-- The bipartite trace identity in §2 has no normalization requirement on the weights. -/
theorem positiveEnergy_eq_half_trace_sq_of_bipartite :
    positiveEnergy A hA = (A ^ 2).trace.re / 2 := by
  rw [← energy_sum_eq_trace_sq A hA, ← positiveEnergy_eq_negativeEnergy_of_bipartite A hA c hc,
    ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

/-- Half the ordered mass counts each weighted bipartite edge once. -/
theorem positiveEnergy_of_bipartite :
    positiveEnergy A hA = (∑ i, ∑ j, ‖A i j‖ ^ 2) / 2 := by
  rw [positiveEnergy_eq_half_trace_sq_of_bipartite A hA c hc, trace_sq_eq_sum_norm_sq A hA]

end Bipartite

/-- Ordinary bipartite graphs have positive square energy equal to their edge count. -/
theorem graphPositiveEnergy_of_isBipartite (hG : G.IsBipartite) :
    graphPositiveEnergy G = (G.edgeFinset.card : ℝ) := by
  obtain ⟨c⟩ := hG
  have hsep : ∀ i j, G.adjMatrix ℂ i j ≠ 0 → c i ≠ c j := by
    intro i j hij
    exact c.valid (by simpa using hij)
  have heq : graphPositiveEnergy G = graphNegativeEnergy G :=
    positiveEnergy_eq_negativeEnergy_of_bipartite _ (G.isHermitian_adjMatrix ℂ) c hsep
  have hs := graph_energy_sum G
  rw [← heq, ← two_mul] at hs
  exact mul_left_cancel₀ two_ne_zero hs

end PositiveSquareEnergy
