module

public import PositiveSquareEnergy.AttachmentDiagonal
public import PositiveSquareEnergy.CycleDeterminant

@[expose] public section

/-!
# Realizations of a labelled cycle

Only the base labels are changed. The effective diagonal retains every
attachment of the realization, and the squared forward moduli count each
edge once in the base mass M.
-/

namespace PositiveSquareEnergy.Realization

open SimpleGraph Matrix Finset
open Complex (I)

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} (R : Realization G)
  (e : cycleGraph n ≃g G)

/-- The weighted base in cyclic order. -/
def cycleBase : Matrix (Fin n) (Fin n) ℂ := R.base.submatrix e e

theorem cycleBase_hermitian : (R.cycleBase e).IsHermitian := by
  exact (R.hermitian.submatrix R.root).submatrix e

theorem cycleBase_zero (i j : Fin n) (h : ¬(cycleGraph n).Adj i j) :
    R.cycleBase e i j = 0 := by
  by_cases he : i = j
  · subst j
    exact R.zero_diag _
  · by_contra hne
    exact h (e.map_adj_iff.mp ((R.support _ _).mpr ⟨e.injective.ne he, hne⟩))

variable [NeZero n]

/-- Forward edge moduli wᵢ, with the last edge returning to zero. -/
noncomputable def cycleModuli (i : Fin n) : ℝ := ‖R.cycleBase e i (i + 1)‖

theorem one_le_cycleModuli (hn : 3 ≤ n) (i : Fin n) : 1 ≤ R.cycleModuli e i := by
  apply R.edgeBound
  exact e.map_adj_iff.mpr ((cycleGraph_adj_iff_step hn i _).mpr (.inl rfl))

theorem norm_cycleProduct_base :
    ‖cycleProduct (R.cycleBase e)‖ = ∏ i, R.cycleModuli e i := by
  exact norm_cycleProduct _

theorem cycleProduct_eq_one (hn : 3 ≤ n) (h : ∀ u v, G.Adj u v → R.base u v = 1) :
    cycleProduct (R.cycleBase e) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply h
  exact e.map_adj_iff.mpr ((cycleGraph_adj_iff_step hn i _).mpr (.inl rfl))

private theorem cycle_row_mass (hn : 3 ≤ n) (i : Fin n) :
    (∑ j, ‖R.cycleBase e i j‖ ^ 2) =
      R.cycleModuli e i ^ 2 + R.cycleModuli e (i - 1) ^ 2 := by
  have hs : (∑ j ∈ (cycleGraph n).neighborFinset i, ‖R.cycleBase e i j‖ ^ 2) =
      ∑ j, ‖R.cycleBase e i j‖ ^ 2 := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hz := R.cycleBase_zero e i j (mt ((cycleGraph n).mem_neighborFinset i j).mpr hj)
    simp [hz]
  rw [← hs]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn' : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  rw [cycleGraph_neighborFinset, sum_pair hn', add_comm]
  unfold cycleModuli
  rw [sub_add_cancel, ← (R.cycleBase_hermitian e).apply i (i - 1), norm_star]

/-- Twice the forward mass is the full ordered base mass, including both orientations. -/
theorem baseWeight_eq_cycleModuli [Fintype V] (hn : 3 ≤ n) :
    R.baseWeight = ∑ i, R.cycleModuli e i ^ 2 := by
  have he : R.baseWeight = (∑ i, ∑ j, ‖R.cycleBase e i j‖ ^ 2) / 2 := by
    unfold baseWeight
    congr 1
    symm
    refine Fintype.sum_equiv e.toEquiv _ _ fun i => ?_
    exact Fintype.sum_equiv e.toEquiv _ _ fun j => rfl
  have hshift : (∑ i, R.cycleModuli e (i - 1) ^ 2) = ∑ i, R.cycleModuli e i ^ 2 := by
    simpa only [finRotate_symm_apply] using
      Equiv.sum_comp (finRotate n).symm (fun i => R.cycleModuli e i ^ 2)
  rw [he]
  simp_rw [R.cycle_row_mass e hn]
  rw [sum_add_distrib, hshift, add_self_div_two]

variable [DecidableEq V]

/-- The full effective diagonal in cyclic order. -/
noncomputable def cycleDiagonal (t : ℝ) (i : Fin n) : ℝ := R.effectiveDiagonal t (e i)

/-- The matching polynomial B evaluated at the actual weights and effective diagonal. -/
noncomputable def cycleB (t : ℝ) : ℝ := cycleMatchingSum (R.cycleModuli e) (R.cycleDiagonal e t)

omit [NeZero n] in
theorem le_cycleDiagonal {t : ℝ} (ht : 0 < t) (i : Fin n) :
    t ≤ R.cycleDiagonal e t i := by
  exact R.le_effectiveDiagonal _ ht

theorem cycleB_pos {t : ℝ} (ht : 0 < t) : 0 < R.cycleB e t := by
  exact cycleMatchingSum_pos _ _ fun i => ht.trans_le (R.le_cycleDiagonal e ht i)

variable [Fintype V]

omit [NeZero n] in
/-- Relabel both coordinates of the reduced matrix, preserving its determinant. -/
theorem det_effectiveMatrix_cycle (t : ℝ) :
    (R.effectiveMatrix t).det =
      (diagonal (fun i => (R.cycleDiagonal e t i : ℂ)) + I • R.cycleBase e).det := by
  rw [← Matrix.det_submatrix_equiv_self e.toEquiv (R.effectiveMatrix t)]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [effectiveMatrix, cycleDiagonal, cycleBase]
  · simp [effectiveMatrix, cycleDiagonal, cycleBase, hij, e.injective.ne hij]

theorem det_effectiveMatrix_cycle_re (hn : 3 ≤ n) (ho : Odd n) (t : ℝ) :
    (R.effectiveMatrix t).det.re = R.cycleB e t := by
  rw [R.det_effectiveMatrix_cycle e t]
  exact det_cycle_re hn ho _ (R.cycleBase_hermitian e) (R.cycleBase_zero e) _

theorem det_effectiveMatrix_cycle_im (hn : 3 ≤ n) (ho : Odd n) (t : ℝ) :
    (R.effectiveMatrix t).det.im =
      2 * (-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct (R.cycleBase e)).re := by
  rw [R.det_effectiveMatrix_cycle e t]
  exact det_cycle_im hn ho _ (R.cycleBase_hermitian e) (R.cycleBase_zero e) _

end PositiveSquareEnergy.Realization
