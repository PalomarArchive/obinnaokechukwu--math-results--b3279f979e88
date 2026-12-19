module

public import PositiveSquareEnergy.SquareUpper

@[expose] public section

/-! # A rank-one shift forces complete adjacency

At equality in the trace-zero square bound the shifted adjacency matrix
is an outer product. Its nonzero diagonal excludes every missing edge.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix Unitary
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem spectral_add_scalar (A : Matrix V V ℂ) (hA : A.IsHermitian) (β : ℝ) :
    A + (β : ℂ) • 1 = conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i => ((hA.eigenvalues i + β : ℝ) : ℂ)) := by
  have hd : (diagonal fun i => ((hA.eigenvalues i + β : ℝ) : ℂ)) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (β : ℂ) • 1 := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    simp
  rw [hd, map_add, map_smul, map_one, ← hA.spectral_theorem]

theorem rank_add_scalar_eq_card_eigenvalues_ne (A : Matrix V V ℂ) (hA : A.IsHermitian) (β : ℝ) :
    (A + (β : ℂ) • 1).rank = Fintype.card {i // hA.eigenvalues i ≠ -β} := by
  conv_lhs => rw [spectral_add_scalar A hA β, conjStarAlgAut_apply, ← coe_star]
  have hneg (r : ℝ) : (r : ℂ) = -(β : ℂ) ↔ r = -β := by
    rw [← Complex.ofReal_neg, Complex.ofReal_inj]
  simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal, add_eq_zero_iff_eq_neg, hneg]

private theorem outer_of_shift (A : Matrix V V ℂ) (hA : A.IsHermitian) (j : V) (β : ℝ)
    (hpos : 0 ≤ hA.eigenvalues j + β) (h : ∀ i, i ≠ j → hA.eigenvalues i = -β) :
    ∃ x : V → ℂ, A + (β : ℂ) • 1 = vecMulVec x (star x) := by
  let U := (hA.eigenvectorUnitary : Matrix V V ℂ)
  let s := Real.sqrt (hA.eigenvalues j + β)
  have hs : (s : ℂ) ^ 2 = ((hA.eigenvalues j + β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos]
  refine ⟨fun i => (s : ℂ) * U i j, ?_⟩
  rw [spectral_add_scalar A hA β, conjStarAlgAut_apply]
  ext u v
  rw [Matrix.mul_apply, sum_eq_single j]
  · rw [mul_diagonal, vecMulVec_apply, Pi.star_apply, star_mul, ← hs]
    change U u j * (s : ℂ) ^ 2 * star (U v j) =
      (s : ℂ) * U u j * (star (U v j) * star (s : ℂ))
    rw [show star (s : ℂ) = (s : ℂ) by simp]
    ring
  · intro i _ hi
    rw [mul_diagonal, h i hi]
    simp
  · simp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem adjacency_shift_rank_one (j : V) (β : ℝ) (hb : 0 < β)
    (hj : 0 < (G.isHermitian_adjMatrix ℂ).eigenvalues j)
    (h : ∀ i, i ≠ j → (G.isHermitian_adjMatrix ℂ).eigenvalues i = -β) :
    let B := G.adjMatrix ℂ + (β : ℂ) • 1
    B.PosSemidef ∧ B.rank = 1 ∧ (∀ i, B i i = (β : ℂ)) ∧
      ∃ x : V → ℂ, B = vecMulVec x (star x) := by
  obtain ⟨x, hx⟩ := outer_of_shift _ (G.isHermitian_adjMatrix ℂ) j β (add_pos hj hb).le h
  refine ⟨?_, le_antisymm ?_ ?_, ?_, x, hx⟩
  · rw [hx]
    exact posSemidef_vecMulVec_self_star x
  · rw [hx]
    exact rank_vecMulVec_le _ _
  · rw [rank_add_scalar_eq_card_eigenvalues_ne _ (G.isHermitian_adjMatrix ℂ)]
    exact Fintype.card_pos_iff.mpr ⟨j, by linarith⟩
  · intro i
    simp

theorem complete_of_card_mul_graphPositiveEnergy_eq (hm : 0 < G.edgeFinset.card)
    (heq : (Fintype.card V : ℝ) * graphPositiveEnergy G =
      2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1)) :
    G = ⊤ := by
  obtain ⟨j, β, hb, hj, h⟩ := adjEigenvalues_of_card_mul_graphPositiveEnergy_eq G hm heq
  obtain ⟨_, _, hd, x, hx⟩ := adjacency_shift_rank_one G j β hb hj h
  have hn (v : V) : x v ≠ 0 := by
    intro hv
    have hvv := hd v
    rw [hx, vecMulVec_apply, hv, zero_mul] at hvv
    exact Complex.ofReal_ne_zero.mpr hb.ne' hvv.symm
  ext u v
  refine ⟨fun ha => ha.ne, fun huv => ?_⟩
  change u ≠ v at huv
  by_contra hnot
  have he := congrArg (fun M : Matrix V V ℂ => M u v) hx
  have hp : x u * star (x v) ≠ 0 := mul_ne_zero (hn u) (star_ne_zero.mpr (hn v))
  apply hp
  simpa [adjMatrix_apply, hnot, Matrix.one_apply, huv, vecMulVec_apply] using he.symm

end PositiveSquareEnergy
