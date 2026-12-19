module

public import PositiveSquareEnergy.CopyIncrement

@[expose] public section

/-!
# Eliminating the common exterior of the two-copy construction

The common exterior has no bipartiteness restriction. Its determinant away
from the root cancels from the quotient of the original and copied determinants.
-/

namespace PositiveSquareEnergy

open Matrix
open Complex (I)

variable {U J : Type*}

section Exterior
variable [Fintype U] [DecidableEq U]

/-- The common diagonal before the interior is attached at the root. -/
noncomputable def commonRootDiagonal (A : Matrix U U ℂ) (r : U) (t : ℝ) : ℂ :=
  (t : ℂ) + rootIncrement
    (A.submatrix (fun i : {i // i ≠ r} => i.val) (fun i : {i // i ≠ r} => i.val))
    (fun i => A i.val r) t

theorem le_commonRootDiagonal_re (A : Matrix U U ℂ) (hA : A.IsHermitian)
    (r : U) {t : ℝ} (ht : 0 < t) : t ≤ (commonRootDiagonal A r t).re := by
  rw [commonRootDiagonal, Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_right (rootIncrement_re_nonneg _ (hA.submatrix _) _ ht)

/-- Shift one diagonal after eliminating all vertices except the root. -/
theorem det_phaseMatrix_add_root (A : Matrix U U ℂ) (hA : A.IsHermitian)
    (r : U) (hr : A r r = 0) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (phaseMatrix A t + single r r z).det =
      (phaseMatrix (A.submatrix (fun i : {i // i ≠ r} => i.val)
        (fun i : {i // i ≠ r} => i.val)) t).det * (commonRootDiagonal A r t + z) := by
  let _ : Unique {i // i = r} :=
    ⟨⟨⟨r, rfl⟩⟩, fun i => Subtype.ext i.property⟩
  let e := Equiv.sumCompl (fun i => i = r)
  let B : Matrix {i // i = r} {i // i = r} ℂ := Matrix.of fun _ _ => (t : ℂ) + z
  let D := A.submatrix (fun i : {i // i ≠ r} => i.val) (fun i : {i // i ≠ r} => i.val)
  let d (i : {i // i ≠ r}) := A i.val r
  have hD : D.IsHermitian := hA.submatrix _
  have he : (phaseMatrix A t + single r r z).submatrix e e =
      fromBlocks B (I • (rootColumn default d)ᴴ) (I • rootColumn default d) (phaseMatrix D t) := by
    ext (i | i) (j | j)
    · have hi : i.val = r := i.property
      have hj : j.val = r := j.property
      simp [e, phaseMatrix, hi, hj, hr, B]
    · have hi : i.val = r := i.property
      have hj : j.val ≠ r := j.property
      simp [e, phaseMatrix, hi, Ne.symm hj, rootColumn, d, Subsingleton.elim default i]
      exact (hA.apply r j.val).symm
    · have hi : i.val ≠ r := i.property
      have hj : j.val = r := j.property
      simp [e, phaseMatrix, hi, hj, Ne.symm hi, rootColumn, d, Subsingleton.elim default j]
    · have hi : i.val ≠ r := i.property
      simp [e, phaseMatrix, Matrix.one_apply, D, Ne.symm hi, Subtype.val_inj]
  rw [← det_submatrix_equiv_self e (phaseMatrix A t + single r r z), he,
    det_schur_root B default D hD d ht,
    Matrix.det_unique (B + single default default (rootIncrement D d t))]
  simp only [Matrix.add_apply, Matrix.single_apply_same, B, Matrix.of_apply]
  rw [add_right_comm]
  rfl

/-- The common exterior cancels, leaving a positive factor and the two root scalars. -/
theorem det_joinedMatrix_div_copies [Fintype J] [DecidableEq J]
    (A : Matrix U U ℂ) (hA : A.IsHermitian) (r : U) (hr : A r r = 0)
    (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ) (c : J → Fin 2)
    (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧
      (phaseMatrix (joinedMatrix A r C b) t).det /
        (phaseMatrix (joinedMatrix A r (copyInterior C) (copyColumn c b)) t).det =
      (s : ℂ) * ((commonRootDiagonal A r t + rootIncrement C b t) /
        (commonRootDiagonal A r t + ((rootIncrement C b t).re : ℂ))) := by
  obtain ⟨u, hu, hdet⟩ := det_phaseMatrix_pos_of_bipartite C hC c hc ht
  have hcopy : (phaseMatrix (copyInterior C) t).det = (u : ℂ) * u := by
    have hb : phaseMatrix (copyInterior C) t = copyInterior (phaseMatrix C t) := by
      ext (i | i) (j | j) <;> simp [phaseMatrix, copyInterior, Matrix.one_apply]
    rw [hb, copyInterior, det_fromBlocks_zero₂₁, hdet]
  refine ⟨u / (u * u), div_pos hu (mul_pos hu hu), ?_⟩
  rw [joinedMatrix, joinedMatrix, det_phaseMatrix_fromBlocks_root _ _ _ hC _ ht,
    det_phaseMatrix_fromBlocks_root _ _ _ (copyInterior_hermitian C hC) _ ht, hdet, hcopy,
    rootIncrement_copy C hC b c hc ht, det_phaseMatrix_add_root A hA r hr _ ht,
    det_phaseMatrix_add_root A hA r hr _ ht, Complex.ofReal_div, Complex.ofReal_mul]
  have hn := det_phaseMatrix_ne_zero _ (hA.submatrix (fun i : {i // i ≠ r} => i.val)) ht
  rw [← div_mul_div_comm, mul_div_mul_left _ _ hn]

end Exterior

end PositiveSquareEnergy
