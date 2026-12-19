module

public import PositiveSquareEnergy.Cone
public import PositiveSquareEnergy.Bipartite

@[expose] public section

/-!
# Block costs and the attachment infimum

The positive part of a realization gives the diagonal residuals and block norms
of `eq:cost`. We sum over ordered pairs of distinct groups. Hermitian symmetry
identifies the two contributions from each unordered pair, including nonedges.
-/

namespace PositiveSquareEnergy

open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {V : Type*} {G : SimpleGraph V}

namespace Realization

variable (R : Realization G)

/-- Restrict a full matrix to the rectangular block of groups u and v. -/
def block (B : Matrix R.Index R.Index ℂ) (u v : V) : Matrix (R.Group u) (R.Group v) ℂ :=
  B.submatrix (fun i => i.val) (fun j => j.val)

variable [DecidableEq V]

/-- The diagonal residual rᵥ in `eq:cost`. -/
noncomputable def residual (v : V) : ℝ :=
  frobeniusSq (R.block R.matrix⁺ v v) - R.attachmentWeightAt v

/-- The Frobenius norm of a positive-part block, denoted by ξᵤᵥ for distinct vertices. -/
noncomputable def blockNorm (u v : V) : ℝ := ‖R.block R.matrix⁺ u v‖

/-- Every block norm is nonnegative. -/
theorem blockNorm_nonneg (u v : V) : 0 ≤ R.blockNorm u v := norm_nonneg _

/-- Opposite blocks of the Hermitian positive part have the same Frobenius norm. -/
theorem blockNorm_comm (u v : V) : R.blockNorm u v = R.blockNorm v u := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg R.matrix)).isHermitian
  unfold blockNorm block
  rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_submatrix, hp.eq]

/-- The principal restriction of the negative part is feasible in the cone formula. -/
theorem residual_nonneg (v : V) : 0 ≤ R.residual v := by
  have he : R.matrix + R.matrix⁻ = R.matrix⁺ :=
    (sub_eq_iff_eq_add.mp (CFC.posPart_sub_negPart R.matrix R.hermitian.isSelfAdjoint)).symm
  have hn := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg R.matrix)).submatrix
    (fun i : R.Group v => i.val)
  rw [residual, sub_nonneg, ← R.positiveEnergy_group v, ← he]
  exact positiveEnergy_le_frobeniusSq_add _ _ _ hn

variable [Fintype V]

/-- The ordered blocks partition all entries of any full matrix. -/
theorem sum_frobeniusSq_block (B : Matrix R.Index R.Index ℂ) :
    (∑ u : V, ∑ v : V, frobeniusSq (R.block B u v)) = frobeniusSq B :=
  R.sum_group_pairs (fun i j => ‖B i j‖ ^ 2)

/-- Formula `eq:cost` with each ordered off-diagonal block counted once. -/
theorem cost_eq_sum :
    R.cost = (∑ v, R.residual v) +
      ∑ u, ∑ v ∈ Finset.univ.erase u, R.blockNorm u v ^ 2 := by
  have row (u : V) :
      (∑ v, frobeniusSq (R.block R.matrix⁺ u v)) =
        frobeniusSq (R.block R.matrix⁺ u u) +
          ∑ v ∈ Finset.univ.erase u, R.blockNorm u v ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ =>
      frobeniusSq_eq_norm_sq (R.block R.matrix⁺ u v))
  rw [cost, ← frobeniusSq_posPart R.matrix R.hermitian, ← R.sum_frobeniusSq_block]
  simp_rw [row]
  rw [Finset.sum_add_distrib, attachmentWeight]
  unfold residual
  rw [Finset.sum_sub_distrib]
  ring

/-- Every realization has nonnegative net cost. -/
theorem cost_nonneg : 0 ≤ R.cost := by
  rw [R.cost_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun v _ => R.residual_nonneg v)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Realization

/-- Zero bounds the costs of all realizations from below. -/
theorem bddBelow_cost [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddBelow (Set.range (fun R : Realization G => R.cost)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact R.cost_nonneg

/-- Every individual realization bounds the attachment infimum from above. -/
theorem Realization.attachmentInf_le (R : Realization G) [DecidableEq V] [Fintype V] :
    attachmentInf G ≤ R.cost :=
  attachmentInf_le_cost R (bddBelow_cost G)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The lower bound on f(G) following `eq:cost`. -/
theorem attachmentInf_nonneg : 0 ≤ attachmentInf G := by
  have : Nonempty (Realization G) := realization_nonempty G
  exact le_ciInf fun R : Realization G => R.cost_nonneg

/-- Ordinary unit weights and singleton attachments give the upper bound on f(G). -/
theorem attachmentInf_le_graphPositiveEnergy [DecidableRel G.Adj] :
    attachmentInf G ≤ graphPositiveEnergy G := by
  have h := (Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)).attachmentInf_le
  rw [Realization.trivial_cost] at h
  exact h

end PositiveSquareEnergy
