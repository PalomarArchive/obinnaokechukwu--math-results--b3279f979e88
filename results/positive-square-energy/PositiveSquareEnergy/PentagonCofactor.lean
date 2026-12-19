module

public import PositiveSquareEnergy.Pentagon
public import PositiveSquareEnergy.PhaseCofactor

@[expose] public section

/-!
# The principal cofactor of the pentagon

Erasing the zero root gives the path on the four successor labels.
Its determinant supplies the numerator of the inverse diagonal entry
in the sharpness construction of `prop:two`.
-/

namespace PositiveSquareEnergy

open Matrix SimpleGraph

/-- The real part of the phase determinant of the five-cycle. -/
noncomputable def pentagonP (t : ℝ) : ℝ := t ^ 5 + 5 * t ^ 3 + 5 * t

/-- The phase determinant of the four-vertex path, as a real polynomial. -/
noncomputable def pentagonQ (t : ℝ) : ℝ := t ^ 4 + 3 * t ^ 2 + 1

theorem pentagonP_pos {t : ℝ} (ht : 0 < t) : 0 < pentagonP t := by
  unfold pentagonP
  positivity

theorem pentagonQ_pos (t : ℝ) : 0 < pentagonQ t := by
  unfold pentagonQ
  positivity

theorem det_phaseMatrix_path_four (t : ℝ) :
    (phaseMatrix ((pathGraph 4).adjMatrix ℂ) t).det = (pentagonQ t : ℂ) := by
  let A := phaseMatrix ((pathGraph 4).adjMatrix ℂ) t
  have he : A = !![(t : ℂ), Complex.I, 0, 0;
      Complex.I, t, Complex.I, 0;
      0, Complex.I, t, Complex.I;
      0, 0, Complex.I, t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, phaseMatrix, Matrix.one_apply, adjMatrix_apply, pathGraph_adj]
  change A.det = _
  rw [he, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, pentagonQ]
  linear_combination (-2 * (t : ℂ) ^ 2 - 1) * Complex.I_sq

theorem det_phaseMatrix_erase_pentagon (t : ℝ) :
    (phaseMatrix (eraseMatrix ((cycleGraph 5).adjMatrix ℂ) 0) t).det =
      (phaseMatrix ((pathGraph 4).adjMatrix ℂ) t).det := by
  let f : Fin 4 → ↥(Finset.univ.erase (0 : Fin 5)) := fun i =>
    ⟨i.succ, Finset.mem_erase.mpr ⟨i.succ_ne_zero, Finset.mem_univ _⟩⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => Fin.succ_injective 4 (congrArg Subtype.val h),
      by simp⟩
  let e := Equiv.ofBijective f hf
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  have hij : (e i).val = (e j).val ↔ i = j := Fin.succ_inj
  have ha : (cycleGraph 5).Adj (e i).val (e j).val ↔ (pathGraph 4).Adj i j := by
    change (cycleGraph 5).Adj i.succ j.succ ↔ _
    fin_cases i <;> fin_cases j <;> decide
  simp only [Matrix.submatrix_apply, phaseMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, eraseMatrix, adjMatrix_apply, Subtype.ext_iff, hij, ha]

theorem inv_phaseMatrix_pentagon_zero {t : ℝ} (ht : 0 < t) :
    (phaseMatrix ((cycleGraph 5).adjMatrix ℂ) t)⁻¹ 0 0 =
      (pentagonQ t : ℂ) / (phaseMatrix ((cycleGraph 5).adjMatrix ℂ) t).det := by
  rw [inv_phaseMatrix_diag _ ((cycleGraph 5).isHermitian_adjMatrix ℂ) 0 ht,
    det_phaseMatrix_erase_pentagon, det_phaseMatrix_path_four]

end PositiveSquareEnergy
