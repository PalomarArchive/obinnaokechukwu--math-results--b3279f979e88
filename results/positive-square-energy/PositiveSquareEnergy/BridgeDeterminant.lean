module

public import PositiveSquareEnergy.PhaseCofactor
public import PositiveSquareEnergy.PhaseBlockSum

@[expose] public section

/-!
# The determinant of two blocks joined by one edge

The imaginary couplings give a positive sign in the Schur update.
Removing the two incident labels gives exactly the second product in
the bridge expansion of `prop:two`.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem det_phaseMatrix_bridge [Fintype V] [Fintype W]
    (A : Matrix V V ℂ) (a : V) (B : Matrix W W ℂ) (hB : B.IsHermitian) (b : W)
    {t : ℝ} (ht : 0 < t) :
    (phaseMatrix (joinedMatrix A a B (Pi.single b 1)) t).det =
      (phaseMatrix A t).det * (phaseMatrix B t).det +
        (phaseMatrix (eraseMatrix A a) t).det * (phaseMatrix (eraseMatrix B b) t).det := by
  rw [joinedMatrix, det_phaseMatrix_fromBlocks_root _ _ _ hB _ ht, rootIncrement_single_one,
    inv_phaseMatrix_diag _ hB _ ht, det_add_single_diag, eraseMatrix_phaseMatrix]
  field_simp [det_phaseMatrix_ne_zero B hB ht]

theorem adjMatrix_eq_joinedMatrix (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (A : SimpleGraph V) [DecidableRel A.Adj] (a : V)
    (B : SimpleGraph W) [DecidableRel B.Adj] (b : W)
    (hl : ∀ i j, G.Adj (.inl i) (.inl j) ↔ A.Adj i j)
    (hr : ∀ i j, G.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hc : ∀ i j, G.Adj (.inl i) (.inr j) ↔ i = a ∧ j = b) :
    G.adjMatrix ℂ = joinedMatrix (A.adjMatrix ℂ) a (B.adjMatrix ℂ) (Pi.single b 1) := by
  ext (i | i) (j | j)
  · simp [joinedMatrix, adjMatrix_apply, hl]
  · by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [joinedMatrix, rootColumn, adjMatrix_apply, hc, hi, hj, Ne.symm]
  · have h (x : W) (y : V) : G.Adj (.inr x) (.inl y) ↔ y = a ∧ x = b :=
      (G.adj_comm _ _).trans (hc y x)
    by_cases hi : i = b <;> by_cases hj : j = a <;>
      simp [joinedMatrix, rootColumn, adjMatrix_apply, h, hi, hj, Ne.symm]
  · simp [joinedMatrix, adjMatrix_apply, hr]

end PositiveSquareEnergy
