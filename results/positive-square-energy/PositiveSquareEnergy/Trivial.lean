module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.Attachments
public import PositiveSquareEnergy.Specialization

@[expose] public section

/-!
# Trivial realizations

The singleton attachments allowed in §2 recover the original Hermitian matrix.
This gives the implication from `eq:strong` to `thm:hermitian` in §4.
-/

namespace PositiveSquareEnergy

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Keep the matrix unchanged and make each vertex the sole member of its group. -/
noncomputable def Realization.trivial [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (hA : A.IsHermitian) (hdiag : ∀ v, A v v = 0)
    (hs : HasSupport A G) (he : EdgeBound A G) (ht : TriangleCondition A G) :
    Realization G where
  Index := V
  group := id
  root := id
  group_root _ := rfl
  matrix := A
  hermitian := hA
  zero_diag := hdiag
  support := hs
  edgeBound := he
  triangleCondition := ht
  cross _ _ _ _ := ⟨rfl, rfl⟩
  bipartite := by
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    intro i j hij
    rcases hij with ⟨hne, ⟨heq, _⟩ | ⟨heq, _⟩⟩
    · exact (hne heq).elim
    · exact (hne heq.symm).elim

/-- With no attachment edges the net cost is the positive energy of the base. -/
theorem Realization.trivial_cost [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (hA : A.IsHermitian) (hdiag : ∀ v, A v v = 0)
    (hs : HasSupport A G) (he : EdgeBound A G) (ht : TriangleCondition A G) :
    (Realization.trivial A hA hdiag hs he ht).cost = positiveEnergy A hA := by
  unfold cost
  change positiveEnergy A hA - _ = positiveEnergy A hA
  rw [sub_eq_self]
  refine Finset.sum_eq_zero ?_
  intro v _
  unfold attachmentWeightAt
  refine div_eq_zero_iff.mpr (.inl ?_)
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  have hi : (i.val : V) = v := i.property
  have hj : (j.val : V) = v := j.property
  change ‖A i.val j.val‖ ^ 2 = 0
  rw [hi, hj, hdiag]
  simp

/-- The ordinary adjacency matrix realizes every finite simple graph. -/
theorem realization_nonempty [Fintype V] (G : SimpleGraph V) : Nonempty (Realization G) := by
  classical
  exact ⟨Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)⟩

/-- For an empty base every realization has zero cost, as stipulated in §2. -/
theorem attachmentInf_empty [Fintype V] [DecidableEq V] [IsEmpty V] (G : SimpleGraph V) :
    attachmentInf G = 0 := by
  have : Nonempty (Realization G) := realization_nonempty G
  have hzero : ∀ R : Realization G, R.cost = 0 := by
    intro R
    have : IsEmpty R.Index := ⟨fun i => isEmptyElim (R.group i)⟩
    simp [Realization.cost, positiveEnergy, Realization.attachmentWeight]
  simp [attachmentInf, hzero]

/-- Compare the real infimum with an individual realization of a bounded family. -/
theorem attachmentInf_le_cost [Fintype V] [DecidableEq V] (R : Realization G)
    (hb : BddBelow (Set.range (fun Q : Realization G => Q.cost))) :
    attachmentInf G ≤ R.cost := by
  exact ciInf_le hb R

/-- The strict gap for the infimum implies the Hermitian statement by trivial attachments. -/
theorem hermitianGap_of_strongGap : StrongGap.{u} → HermitianGap.{u} := by
  intro gap V _ _ G _ A hA hdiag hs connected many he ht
  have lower := gap V G connected many
  have hb : BddBelow (Set.range fun R : Realization G => R.cost) := by
    by_contra hunbounded
    have hzero : attachmentInf G = 0 := Real.sInf_of_not_bddBelow hunbounded
    rw [hzero] at lower
    exact (not_lt_of_ge (by positivity : 0 ≤ (Fintype.card V : ℝ) + 1 / 16)) lower
  have upper := attachmentInf_le_cost (Realization.trivial A hA hdiag hs he ht) hb
  rw [Realization.trivial_cost] at upper
  exact lt_of_lt_of_le lower upper

end PositiveSquareEnergy
