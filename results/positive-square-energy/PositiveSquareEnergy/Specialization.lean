module

public import PositiveSquareEnergy.Statements

@[expose] public section

/-!
# Unit adjacency specialization

The last proof in §4 takes every base weight equal to one to deduce
`thm:ordinary` from `thm:hermitian`.
-/

namespace PositiveSquareEnergy

universe u

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordinary adjacency matrix has support exactly `G`. -/
theorem hasSupport_adjMatrix : HasSupport (G.adjMatrix ℂ) G := by
  intro u v
  by_cases h : G.Adj u v
  · simp [h, h.ne]
  · simp [h]

/-- Ordinary edges attain the lower bound in `eq:hyp`. -/
theorem edgeBound_adjMatrix : EdgeBound (G.adjMatrix ℂ) G := by
  intro u v huv
  simp [huv]

/-- Every ordinary triangle has product one. -/
theorem triangleCondition_adjMatrix : TriangleCondition (G.adjMatrix ℂ) G := by
  intro u v w huv hvw hwu
  simp [huv, hvw, hwu]

/-- The Hermitian strict gap implies the ordinary strict gap on the same vertex type. -/
theorem ordinaryGap_of_hermitianGap : HermitianGap.{u} → OrdinaryGap.{u} := by
  intro gap V _ _ G _ connected many
  exact gap V G (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) connected many
    (edgeBound_adjMatrix G) (triangleCondition_adjMatrix G)

end PositiveSquareEnergy
