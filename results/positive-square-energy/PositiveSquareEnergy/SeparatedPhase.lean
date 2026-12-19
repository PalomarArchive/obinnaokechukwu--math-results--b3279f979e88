module

public import PositiveSquareEnergy.CutRealization
public import PositiveSquareEnergy.AttachmentDiagonal

@[expose] public section

/-! # The single-root determinant and argument on the separated side

The interior determinant is a positive real factor. The normalized phase
of the separated realization is the argument of t plus the Schur increment.
-/

namespace PositiveSquareEnergy.Realization

open Finset Matrix

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (R : Realization G)
    {u : V} {U : Finset V}

theorem effectiveDiagonal_cutSeparated_root (h : CutSide G u U) (t : ℝ) :
    (R.cutSeparated h).effectiveDiagonal t ⟨u, mem_insert_self _ _⟩ = t := by
  have := R.cutSeparated_interior_empty h
  simp [effectiveDiagonal, rootIncrement, dotProduct]

theorem det_phaseMatrix_cutSeparated (h : CutSide G u U) {t : ℝ} (ht : 0 < t) :
    (phaseMatrix (R.cutSeparated h).matrix t).det =
      (phaseMatrix (R.cutInteriorMatrix U) t).det *
        ((t : ℂ) + rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t) := by
  rw [R.cutSeparated_matrix h]
  refine (det_phaseMatrix_fromBlocks_root (0 : Matrix Unit Unit ℂ) () _
    (R.cutInteriorMatrix_hermitian U) (R.cutColumn u U) ht).trans ?_
  rw [Matrix.det_unique (n := Unit)]
  simp [phaseMatrix]

theorem det_phaseMatrix_cutInterior_pos (U : Finset V) (hb : (G.induce (U : Set V)).IsBipartite)
    {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (phaseMatrix (R.cutInteriorMatrix U) t).det = (r : ℂ) := by
  obtain ⟨c, hc⟩ := R.cutInterior_coloring U hb
  exact det_phaseMatrix_pos_of_bipartite _ (R.cutInteriorMatrix_hermitian U) c hc ht

/-- Positivity on the whole ray identifies the normalized phase of B with the scalar argument. -/
theorem phase_cutSeparated (h : CutSide G u U) (hb : (G.induce (U : Set V)).IsBipartite)
    {t : ℝ} (ht : 0 < t) :
    phase (R.cutSeparated h).matrix (R.cutSeparated h).hermitian t =
      ((t : ℂ) + rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t).arg := by
  have hpos (s : ℝ) (hs : 0 < s) : 0 < (phaseMatrix (R.cutSeparated h).matrix s).det.re := by
    obtain ⟨a, ha, hdet⟩ := R.det_phaseMatrix_cutInterior_pos U hb hs
    rw [R.det_phaseMatrix_cutSeparated h hs, hdet]
    have hnon := rootIncrement_re_nonneg _ (R.cutInteriorMatrix_hermitian U)
      (R.cutColumn u U) hs
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
    exact mul_pos ha (add_pos_of_pos_of_nonneg hs hnon)
  obtain ⟨a, ha, hdet⟩ := R.det_phaseMatrix_cutInterior_pos U hb ht
  have he := phase_eq_arg_of_re_pos _ (R.cutSeparated h).hermitian hpos ht
  dsimp only at he
  rw [he, R.det_phaseMatrix_cutSeparated h ht, hdet, Complex.arg_real_mul _ ha]

end PositiveSquareEnergy.Realization
