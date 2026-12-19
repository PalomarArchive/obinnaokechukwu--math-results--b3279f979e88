module

public import PositiveSquareEnergy.GraphPhase

@[expose] public section

/-! # Principal cofactors and phase resolvents

The erased principal submatrix retains all original labels except the
chosen vertex. Expanding a diagonal update gives its determinant with
positive sign.
-/

namespace PositiveSquareEnergy

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ)

/-- Remove row and column a, keeping all other indices. -/
def eraseMatrix (a : V) : Matrix ↥(univ.erase a) ↥(univ.erase a) ℂ :=
  A.submatrix Subtype.val Subtype.val

theorem eraseMatrix_phaseMatrix (a : V) (t : ℝ) :
    eraseMatrix (phaseMatrix A t) a = phaseMatrix (eraseMatrix A a) t := by
  ext i j
  simp only [eraseMatrix, phaseMatrix, submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]

theorem adjugate_diag_eq_det_eraseMatrix (a : V) :
    A.adjugate a a = (eraseMatrix A a).det := by
  let S := ({a} : Finset V)
  let T := univ.erase a
  have hd : Disjoint S T := disjoint_singleton_left.mpr (notMem_erase _ _)
  have hu : S ∪ T = univ := by
    rw [show S = {a} from rfl, singleton_union, insert_erase (mem_univ _)]
  let e := partitionEquiv S T hd hu
  let C : Matrix T S ℂ := Matrix.of fun i j => A i.val j.val
  have ha (i : S) : i.val = a := mem_singleton.mp i.prop
  have hn (i : T) : i.val ≠ a := (mem_erase.mp i.prop).1
  have he : (A.updateRow a (Pi.single a 1)).submatrix e e =
      fromBlocks 1 0 C (eraseMatrix A a) := by
    ext (i | i) (j | j)
    · change A.updateRow a (Pi.single a 1) i.val j.val = (1 : Matrix S S ℂ) i j
      rw [ha i, ha j, updateRow_self, Pi.single_eq_same,
        show i = j from Subtype.ext ((ha i).trans (ha j).symm), Matrix.one_apply_eq]
    · change A.updateRow a (Pi.single a 1) i.val j.val = 0
      rw [ha i, updateRow_self, Pi.single_eq_of_ne (hn j)]
    · change A.updateRow a (Pi.single a 1) i.val j.val = A i.val j.val
      rw [updateRow_ne (hn i)]
    · change A.updateRow a (Pi.single a 1) i.val j.val = A i.val j.val
      rw [updateRow_ne (hn i)]
  rw [adjugate_apply, ← det_submatrix_equiv_self e, he, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem det_add_single_diag (a : V) (z : ℂ) :
    (A + single a a z).det = A.det + z * (eraseMatrix A a).det := by
  have he : A + single a a z = A.updateRow a (A a + z • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst i
      rw [updateRow_self]
      by_cases hj : j = a <;> simp [hj, Ne.symm]
    rw [updateRow_ne hi]
    simp [Ne.symm hi]
  rw [he, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, ← adjugate_apply,
    adjugate_diag_eq_det_eraseMatrix]

theorem inv_phaseMatrix_diag (hA : A.IsHermitian) (a : V) {t : ℝ} (ht : 0 < t) :
    (phaseMatrix A t)⁻¹ a a = (phaseMatrix (eraseMatrix A a) t).det / (phaseMatrix A t).det := by
  have hd := det_phaseMatrix_ne_zero A hA ht
  rw [eq_div_iff hd, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    adjugate_diag_eq_det_eraseMatrix, eraseMatrix_phaseMatrix]
  field_simp

end PositiveSquareEnergy
