module

public import PositiveSquareEnergy.Resolvent
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Simultaneous Schur complements for disjoint attachment interiors

Every root has one column supported on its own interior. Eliminating the
interiors together contributes the diagonal of their individual quadratic
forms. The interior determinant is positive for bipartite support.
-/

namespace PositiveSquareEnergy

open Matrix
open Complex (I)

variable {V : Type*} [DecidableEq V] {J : V → Type*}

/-- The column at root v is supported on its own interior fibre. -/
def blockColumns (b : ∀ v, J v → ℂ) : Matrix (Σ v, J v) V ℂ :=
  Matrix.of fun i v => if i.1 = v then b i.1 i.2 else 0

/-- The phase matrix of a disjoint union is the union of the individual phase matrices. -/
theorem phaseMatrix_blockDiagonal [∀ v, DecidableEq (J v)]
    (C : ∀ v, Matrix (J v) (J v) ℂ) (t : ℝ) :
    phaseMatrix (blockDiagonal' C) t = blockDiagonal' (fun v => phaseMatrix (C v) t) := by
  unfold phaseMatrix
  change _ = blockDiagonal' ((t : ℂ) • (1 : ∀ v, Matrix (J v) (J v) ℂ) + I • C)
  rw [blockDiagonal'_add, blockDiagonal'_smul, blockDiagonal'_one, blockDiagonal'_smul]

variable [Fintype V] [∀ v, Fintype (J v)]

/-- The product acts separately on the vector in each fibre. -/
theorem blockDiagonal_mul_blockColumns (D : ∀ v, Matrix (J v) (J v) ℂ) (b : ∀ v, J v → ℂ) :
    blockDiagonal' D * blockColumns b = blockColumns (fun v => D v *ᵥ b v) := by
  ext ⟨u, i⟩ v
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single u]
  · by_cases huv : u = v
    · subst v
      simp [blockColumns, Matrix.mulVec, dotProduct]
    · simp [blockColumns, huv]
  · intro w hw
    exact Finset.sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ i j hw.symm, zero_mul]

/-- Different columns have disjoint supports. -/
theorem blockColumns_conjTranspose_mul (b c : ∀ v, J v → ℂ) :
    (blockColumns b)ᴴ * blockColumns c = diagonal (fun v => star (b v) ⬝ᵥ c v) := by
  ext u v
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single u]
  · by_cases huv : u = v
    · subst v
      simp [blockColumns, dotProduct]
    · simp [blockColumns, huv]
  · intro w hw
    simp [blockColumns, hw]

variable [∀ v, DecidableEq (J v)]

/-- Bipartite interiors yield a positive determinant for the combined interior block. -/
theorem det_blockDiagonal_phaseMatrix_pos (C : ∀ v, Matrix (J v) (J v) ℂ)
    (hC : ∀ v, (C v).IsHermitian)
    (hc : ∀ v, ∃ c : J v → Fin 2, ∀ i j, C v i j ≠ 0 → c i ≠ c j) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (blockDiagonal' (fun v => phaseMatrix (C v) t)).det = (r : ℂ) := by
  rw [← phaseMatrix_blockDiagonal]
  have hm : (blockDiagonal' C).IsHermitian := by
    rw [IsHermitian, blockDiagonal'_conjTranspose]
    exact congrArg blockDiagonal' (funext fun v => (hC v).eq)
  choose c hcol using hc
  refine det_phaseMatrix_pos_of_bipartite _ hm (fun i => c i.1 i.2) ?_ ht
  rintro ⟨u, i⟩ ⟨v, j⟩ hn
  by_cases huv : u = v
  · subst v
    exact hcol u i j (by simpa only [blockDiagonal'_apply_eq] using hn)
  · exact (hn (blockDiagonal'_apply_ne C i j huv)).elim

/-- The Schur complement adds one quadratic form to each root diagonal entry. -/
theorem det_schur_attachments (A : Matrix V V ℂ) (C : ∀ v, Matrix (J v) (J v) ℂ)
    (hC : ∀ v, (C v).IsHermitian) (b : ∀ v, J v → ℂ) {t : ℝ} (ht : 0 < t) :
    (fromBlocks A (I • (blockColumns b)ᴴ) (I • blockColumns b)
      (blockDiagonal' (fun v => phaseMatrix (C v) t))).det =
      (blockDiagonal' (fun v => phaseMatrix (C v) t)).det *
        (A + diagonal (fun v => rootIncrement (C v) (b v) t)).det := by
  let D (v : V) := phaseMatrix (C v) t
  have hd (v : V) : IsUnit (D v).det := by
    exact isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero (C v) (hC v) ht)
  let : Invertible (blockDiagonal' D) :=
    ⟨blockDiagonal' (fun v => (D v)⁻¹), by
      rw [← blockDiagonal'_mul]
      have he : (fun v => (D v)⁻¹ * D v) = (1 : ∀ v, Matrix (J v) (J v) ℂ) :=
        funext fun v => Matrix.nonsing_inv_mul _ (hd v)
      rw [he, blockDiagonal'_one], by
      rw [← blockDiagonal'_mul]
      have he : (fun v => D v * (D v)⁻¹) = (1 : ∀ v, Matrix (J v) (J v) ℂ) :=
        funext fun v => Matrix.mul_nonsing_inv _ (hd v)
      rw [he, blockDiagonal'_one]⟩
  rw [det_fromBlocks₂₂]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add, Matrix.mul_assoc]
  change _ * (A + (blockColumns b)ᴴ *
    (blockDiagonal' (fun v => (D v)⁻¹) * blockColumns b)).det = _
  rw [blockDiagonal_mul_blockColumns, blockColumns_conjTranspose_mul]
  rfl

end PositiveSquareEnergy
