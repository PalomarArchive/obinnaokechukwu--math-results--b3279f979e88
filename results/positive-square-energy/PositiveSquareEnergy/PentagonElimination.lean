module

public import PositiveSquareEnergy.PhaseBlockSum
public import PositiveSquareEnergy.PentagonGraphs
public import PositiveSquareEnergy.PentagonCofactor

@[expose] public section

/-!
# Elimination of the two pentagons and the leaves

In the sharpness example of `prop:two`, the two root entries and all
pendant edges form one column. Eliminating that interior gives the two
determinant factorizations with the original labels of `pentagonLeaves`.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix

variable (r : ℕ)

/-- The two pentagons and r isolated vertices left after removing the center. -/
noncomputable def pentagonInterior :
    Matrix ((Fin 5 ⊕ Fin 5) ⊕ Fin r) ((Fin 5 ⊕ Fin 5) ⊕ Fin r) ℂ :=
  fromBlocks (copyInterior ((cycleGraph 5).adjMatrix ℂ)) 0 0 0

/-- The incidences of the subdivision vertex with its two roots and its leaves. -/
noncomputable def pentagonColumn : (Fin 5 ⊕ Fin 5) ⊕ Fin r → ℂ :=
  Sum.elim (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) (fun _ => 1)

theorem adjMatrix_pentagonLeaves :
    (pentagonLeaves r).adjMatrix ℂ =
      joinedMatrix (0 : Matrix Unit Unit ℂ) () (pentagonInterior r) (pentagonColumn r) := by
  ext (_ | ((i | i) | i)) (_ | ((j | j) | j)) <;>
    rw [adjMatrix_apply] <;>
    simp [joinedMatrix, pentagonInterior, pentagonColumn, copyInterior, rootColumn,
      adjMatrix_apply, pentagonLeaves, pentagonJoin, Pi.single_apply]

theorem det_phaseMatrix_pentagonInterior (t : ℝ) :
    (phaseMatrix (pentagonInterior r) t).det =
      (t : ℂ) ^ r * graphPhaseDet (cycleGraph 5) t ^ 2 := by
  rw [pentagonInterior, det_phaseMatrix_blockSum, det_phaseMatrix_zero_fin, copyInterior,
    det_phaseMatrix_blockSum, graphPhaseDet, pow_two, mul_comm]

private theorem pentagonInterior_hermitian : (pentagonInterior r).IsHermitian := by
  exact (copyInterior_hermitian _ ((cycleGraph 5).isHermitian_adjMatrix ℂ)).fromBlocks
    (by simp) isHermitian_zero

theorem rootIncrement_pentagonInterior {t : ℝ} (ht : 0 < t) :
    rootIncrement (pentagonInterior r) (pentagonColumn r) t =
      (r : ℂ) / (t : ℂ) + 2 * (pentagonQ t : ℂ) / graphPhaseDet (cycleGraph 5) t := by
  have h := (cycleGraph 5).isHermitian_adjMatrix ℂ
  rw [pentagonInterior, pentagonColumn, rootIncrement_blockSum _ (copyInterior_hermitian _ h)
    _ _ isHermitian_zero _ ht, rootIncrement_zero_ones r ht, copyInterior,
    rootIncrement_blockSum _ h _ _ h _ ht, rootIncrement_single_one]
  rw [inv_phaseMatrix_pentagon_zero ht, graphPhaseDet]
  ring

/-- Eliminate the two pentagons and the leaf block in a single Schur step. -/
theorem graphPhaseDet_pentagonLeaves_schur {t : ℝ} (ht : 0 < t) :
    graphPhaseDet (pentagonLeaves r) t =
      (t : ℂ) ^ r * graphPhaseDet (cycleGraph 5) t ^ 2 *
      ((t : ℂ) + (r : ℂ) / t + 2 * (pentagonQ t : ℂ) / graphPhaseDet (cycleGraph 5) t) := by
  rw [graphPhaseDet, adjMatrix_pentagonLeaves, joinedMatrix,
    det_phaseMatrix_fromBlocks_root _ _ _ (pentagonInterior_hermitian r) _ ht,
    det_phaseMatrix_pentagonInterior, rootIncrement_pentagonInterior r ht, Matrix.det_unique]
  simp [phaseMatrix, add_assoc]

/-- The two non-real factors used to normalize the whole graph phase. -/
theorem graphPhaseDet_pentagonLeaves {t : ℝ} (ht : 0 < t) :
    graphPhaseDet (pentagonLeaves r) t =
      (t : ℂ) ^ r * graphPhaseDet (cycleGraph 5) t *
      (((t : ℂ) + (r : ℂ) / t) * graphPhaseDet (cycleGraph 5) t + 2 * (pentagonQ t : ℂ)) := by
  rw [graphPhaseDet_pentagonLeaves_schur r ht]
  have hn := graphPhaseDet_ne_zero (cycleGraph 5) ht
  field_simp

end PositiveSquareEnergy
