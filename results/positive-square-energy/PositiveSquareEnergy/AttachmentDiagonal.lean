module

public import PositiveSquareEnergy.AttachmentBlocks
public import PositiveSquareEnergy.BipartiteResolvent

@[expose] public section

/-!
# Elimination of all bipartite attachment interiors

Reindex the realization by its roots and all remaining vertices. For t > 0,
the full determinant is a positive real multiple of the determinant on the
roots with a real diagonal bounded below by t, as in `eq:diagonal`.
-/

namespace PositiveSquareEnergy.Realization

open Matrix
open Complex (I)

universe u

variable {V : Type u} {G : SimpleGraph V} (R : Realization G)

/-- Split the full index set into the roots and all interior vertices. -/
noncomputable def attachmentEquiv : V ⊕ (Σ v, R.Interior v) ≃ R.Index :=
  Equiv.ofBijective (Sum.elim R.root (fun i : Σ v, R.Interior v => i.2.val)) (by
    constructor
    · rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) he
      · change R.root u = R.root v at he
        have huv : u = v := by simpa only [R.group_root] using congrArg R.group he
        rw [huv]
      · change R.root u = j.val at he
        have huv : u = v := by
          simpa only [R.group_root, j.property.1] using congrArg R.group he
        subst u
        exact (j.property.2 he.symm).elim
      · change i.val = R.root v at he
        have huv : u = v := by
          simpa only [R.group_root, i.property.1] using congrArg R.group he
        subst v
        exact (i.property.2 he).elim
      · change i.val = j.val at he
        have huv : u = v := by
          simpa only [i.property.1, j.property.1] using congrArg R.group he
        subst v
        rw [Subtype.ext he]
    · intro i
      by_cases h : i = R.root (R.group i)
      · exact ⟨.inl (R.group i), h.symm⟩
      · exact ⟨.inr ⟨R.group i, i, rfl, h⟩, rfl⟩)

variable [DecidableEq V]

/-- Only a root couples its own interior to the base. -/
theorem matrix_attachmentBlocks :
    R.matrix.submatrix R.attachmentEquiv R.attachmentEquiv =
      fromBlocks R.base (blockColumns R.interiorColumn)ᴴ (blockColumns R.interiorColumn)
        (blockDiagonal' R.interiorMatrix) := by
  have outside {u : V} (i : R.Interior u) (j : R.Index) (hne : u ≠ R.group j) :
      R.matrix i.val j = 0 := by
    by_contra hm
    have he := (R.cross i.val j (by rwa [i.property.1]) hm).1
    rw [i.property.1] at he
    exact i.property.2 he
  have column {u : V} (i : R.Interior u) (v : V) :
      R.matrix i.val (R.root v) = blockColumns R.interiorColumn ⟨u, i⟩ v := by
    by_cases huv : u = v
    · subst v
      simp [blockColumns, interiorColumn]
    · rw [outside i _ (by rwa [R.group_root])]
      simp [blockColumns, huv]
  ext (u | ⟨u, i⟩) (v | ⟨v, j⟩)
  · rfl
  · change R.matrix (R.root u) j.val = star (blockColumns R.interiorColumn ⟨v, j⟩ u)
    rw [← column j u, R.hermitian.apply]
  · exact column i v
  · change R.matrix i.val j.val = blockDiagonal' R.interiorMatrix ⟨u, i⟩ ⟨v, j⟩
    by_cases huv : u = v
    · subst v
      rw [blockDiagonal'_apply_eq]
      rfl
    · rw [outside i j.val (by rwa [j.property.1]), blockDiagonal'_apply_ne _ _ _ huv]

/-- The real coefficient aᵥ(t) of `eq:diagonal`. -/
noncomputable def effectiveDiagonal (t : ℝ) (v : V) : ℝ :=
  t + (rootIncrement (R.interiorMatrix v) (R.interiorColumn v) t).re

/-- The matrix remaining after eliminating every attachment interior. -/
noncomputable def effectiveMatrix (t : ℝ) : Matrix V V ℂ :=
  diagonal (fun v => (R.effectiveDiagonal t v : ℂ)) + I • R.base

/-- Each eliminated group contributes a nonnegative real increment. -/
theorem le_effectiveDiagonal (v : V) {t : ℝ} (ht : 0 < t) :
    t ≤ R.effectiveDiagonal t v := by
  exact le_add_of_nonneg_right
    (rootIncrement_re_nonneg _ (R.interiorMatrix_hermitian v) (R.interiorColumn v) ht)

variable [Fintype V]

/-- Equation `eq:diagonal` with the strictly positive real determinant factor. -/
theorem det_phaseMatrix_eq_effectiveMatrix {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (phaseMatrix R.matrix t).det = (r : ℂ) * (R.effectiveMatrix t).det := by
  have reindex : (phaseMatrix R.matrix t).submatrix R.attachmentEquiv R.attachmentEquiv =
      fromBlocks (phaseMatrix R.base t) (I • (blockColumns R.interiorColumn)ᴴ)
        (I • blockColumns R.interiorColumn)
        (blockDiagonal' (fun v => phaseMatrix (R.interiorMatrix v) t)) := by
    have hp : (phaseMatrix R.matrix t).submatrix R.attachmentEquiv R.attachmentEquiv =
        phaseMatrix (R.matrix.submatrix R.attachmentEquiv R.attachmentEquiv) t := by
      ext i j
      simp [phaseMatrix, Matrix.one_apply]
    rw [hp, R.matrix_attachmentBlocks, ← phaseMatrix_blockDiagonal]
    ext (i | i) (j | j) <;> simp [phaseMatrix, Matrix.one_apply]
  have diag : phaseMatrix R.base t +
      diagonal (fun v => rootIncrement (R.interiorMatrix v) (R.interiorColumn v) t) =
        R.effectiveMatrix t := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hr : ((rootIncrement (R.interiorMatrix i) (R.interiorColumn i) t).re : ℂ) =
          rootIncrement (R.interiorMatrix i) (R.interiorColumn i) t :=
        Complex.ext rfl (R.rootIncrement_interior_im i ht).symm
      simp [phaseMatrix, effectiveMatrix, effectiveDiagonal, hr, add_right_comm]
    · simp [phaseMatrix, effectiveMatrix, hij]
  have coloring (v : V) : ∃ c : R.Interior v → Fin 2,
      ∀ i j, R.interiorMatrix v i j ≠ 0 → c i ≠ c j := by
    obtain ⟨c, hc, _⟩ := R.interior_coloring v
    exact ⟨c, hc⟩
  obtain ⟨r, hr, he⟩ := det_blockDiagonal_phaseMatrix_pos R.interiorMatrix
    R.interiorMatrix_hermitian coloring ht
  refine ⟨r, hr, ?_⟩
  rw [← det_submatrix_equiv_self R.attachmentEquiv (phaseMatrix R.matrix t), reindex,
    det_schur_attachments _ _ R.interiorMatrix_hermitian _ ht, he, diag]

/-- The reduced determinant stays nonzero on the positive ray. -/
theorem det_effectiveMatrix_ne_zero {t : ℝ} (ht : 0 < t) :
    (R.effectiveMatrix t).det ≠ 0 := by
  obtain ⟨r, _, he⟩ := R.det_phaseMatrix_eq_effectiveMatrix ht
  intro hz
  exact det_phaseMatrix_ne_zero _ R.hermitian ht (by rw [he, hz, mul_zero])

/-- A reduced determinant with positive real part gives the full continuous phase. -/
theorem phase_eq_arg_effectiveMatrix_of_re_pos
    (hre : ∀ t, 0 < t → 0 < (R.effectiveMatrix t).det.re) :
    Set.EqOn (phase R.matrix R.hermitian) (fun t => (R.effectiveMatrix t).det.arg)
      (Set.Ioi 0) := by
  have hfull (t : ℝ) (ht : 0 < t) : 0 < (phaseMatrix R.matrix t).det.re := by
    obtain ⟨r, hr, he⟩ := R.det_phaseMatrix_eq_effectiveMatrix ht
    rw [he, Complex.re_ofReal_mul]
    exact mul_pos hr (hre t ht)
  intro t ht
  have hp := phase_eq_arg_of_re_pos R.matrix R.hermitian hfull ht
  obtain ⟨r, hr, he⟩ := R.det_phaseMatrix_eq_effectiveMatrix ht
  exact hp.trans ((congrArg Complex.arg he).trans (Complex.arg_real_mul _ hr))

end PositiveSquareEnergy.Realization
