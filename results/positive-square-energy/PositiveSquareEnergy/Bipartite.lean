module

public import PositiveSquareEnergy.Mass
public import PositiveSquareEnergy.Trivial
public import PositiveSquareEnergy.Spectral
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Energy of bipartite bases and attachments

A two-colouring on the base extends to the full matrix by aligning the colours
within each group at its root. This yields the bipartite formulas of §2 and
the tree and bipartite rank-one values in `tab:rank`.
-/

namespace PositiveSquareEnergy

variable {V : Type*} {G : SimpleGraph V}

/-- Each diagonal group block has positive energy Wᵥ, for any base graph. -/
theorem Realization.positiveEnergy_group [DecidableEq V] (R : Realization G) (v : V) :
    positiveEnergy (R.matrix.submatrix (fun i : R.Group v => i.val) (fun i : R.Group v => i.val))
      (R.hermitian.submatrix (fun i : R.Group v => i.val)) = R.attachmentWeightAt v := by
  obtain ⟨c⟩ := R.bipartite
  refine positiveEnergy_of_bipartite _ _ (fun i => c i.val) ?_
  intro i j hn
  change R.matrix i j ≠ 0 at hn
  have hne : i.val ≠ j.val := fun h => hn (h ▸ R.zero_diag _)
  exact c.valid ⟨hne, Or.inl ⟨i.property.trans j.property.symm, hn⟩⟩

/-- Align each internal colouring at its root to extend a given base bipartition. -/
theorem Realization.exists_coloring_of_isBipartite (R : Realization G) (hG : G.IsBipartite) :
    ∃ c : R.Index → Fin 2, ∀ i j, R.matrix i j ≠ 0 → c i ≠ c j := by
  obtain ⟨c⟩ := R.bipartite
  obtain ⟨b⟩ := hG
  let align (v : V) := Equiv.swap (c (R.root v)) (b v)
  let d (i : R.Index) := align (R.group i) (c i)
  have root (v : V) : d (R.root v) = b v := by simp [d, align, R.group_root]
  refine ⟨d, ?_⟩
  intro i j hn
  by_cases h : R.group i = R.group j
  · have hne : i ≠ j := by
      rintro rfl
      exact hn (R.zero_diag i)
    have hc : c i ≠ c j := c.valid ⟨hne, Or.inl ⟨h, hn⟩⟩
    unfold d
    rw [h]
    exact (align _).injective.ne hc
  · obtain ⟨hi, hj⟩ := R.cross i j h hn
    have hadj : G.Adj (R.group i) (R.group j) := by
      refine (R.support _ _).mpr ⟨h, ?_⟩
      change R.matrix (R.root (R.group i)) (R.root (R.group j)) ≠ 0
      rwa [← hi, ← hj]
    have hi' : d i = b (R.group i) := (congrArg d hi).trans (root _)
    have hj' : d j = b (R.group j) := (congrArg d hj).trans (root _)
    rw [hi', hj']
    exact b.valid hadj

/-- Bipartiteness precludes a triangle, so its product condition is automatic. -/
theorem triangleCondition_of_isBipartite (hG : G.IsBipartite) (A : Matrix V V ℂ) :
    TriangleCondition A G := by
  obtain ⟨c⟩ := hG
  intro u v w huv hvw hwu
  have h₁ := c.valid huv
  have h₂ := c.valid hvw
  have h₃ := c.valid hwu
  omega

variable [Fintype V] [DecidableEq V]

/-- For bipartite bases the total energy is M + W, so the net cost equals M. -/
theorem Realization.cost_of_isBipartite (R : Realization G) (hG : G.IsBipartite) :
    R.cost = R.baseWeight := by
  obtain ⟨c, hc⟩ := R.exists_coloring_of_isBipartite hG
  rw [cost, positiveEnergy_of_bipartite _ _ c hc, R.sum_matrix_norm_sq]
  ring

variable [DecidableRel G.Adj]

/-- Every bipartite base has f(G) = m, with no connectedness hypothesis. -/
theorem attachmentInf_of_isBipartite (hG : G.IsBipartite) :
    attachmentInf G = (G.edgeFinset.card : ℝ) := by
  have : Nonempty (Realization G) := realization_nonempty G
  have lower (R : Realization G) : (G.edgeFinset.card : ℝ) ≤ R.cost := by
    rw [R.cost_of_isBipartite hG]
    exact R.card_edgeFinset_le_baseWeight
  apply le_antisymm
  · have hb : BddBelow (Set.range fun R : Realization G => R.cost) := by
      refine ⟨(G.edgeFinset.card : ℝ), ?_⟩
      rintro _ ⟨R, rfl⟩
      exact lower R
    have upper := attachmentInf_le_cost (Realization.trivial (G.adjMatrix ℂ)
      (G.isHermitian_adjMatrix ℂ) (G.isAdjMatrix_adjMatrix ℂ).apply_diag
      (hasSupport_adjMatrix G) (edgeBound_adjMatrix G) (triangleCondition_adjMatrix G)) hb
    rw [Realization.trivial_cost] at upper
    exact upper.trans_eq (graphPositiveEnergy_of_isBipartite G hG)
  · exact le_ciInf lower

/-- The strict bound in `eq:strong` holds for bipartite bases at the edge threshold. -/
theorem attachmentInf_gt_of_isBipartite (hG : G.IsBipartite)
    (hm : Fintype.card V + 1 ≤ G.edgeFinset.card) :
    attachmentInf G > (Fintype.card V : ℝ) + 1 / 16 := by
  rw [attachmentInf_of_isBipartite hG]
  have h : (Fintype.card V : ℝ) + 1 ≤ G.edgeFinset.card := by exact_mod_cast hm
  exact lt_of_lt_of_le (add_lt_add_right (by norm_num : (1 : ℝ) / 16 < 1) _) h

/-- The Hermitian strict gap on bipartite supports, allowing arbitrary edge phases. -/
theorem positiveEnergy_gt_of_isBipartite (hG : G.IsBipartite)
    (hm : Fintype.card V + 1 ≤ G.edgeFinset.card)
    (A : Matrix V V ℂ) (hA : A.IsHermitian) (hdiag : ∀ v, A v v = 0)
    (hs : HasSupport A G) (he : EdgeBound A G) :
    positiveEnergy A hA > (Fintype.card V : ℝ) + 1 / 16 := by
  have ht := triangleCondition_of_isBipartite hG A
  have lt := attachmentInf_gt_of_isBipartite hG hm
  rw [attachmentInf_of_isBipartite hG] at lt
  rw [← Realization.trivial_cost A hA hdiag hs he ht, Realization.cost_of_isBipartite _ hG]
  exact lt_of_lt_of_le lt (Realization.card_edgeFinset_le_baseWeight _)

/-- The ordinary strict gap for bipartite graphs at the edge threshold. -/
theorem graphPositiveEnergy_gt_of_isBipartite (hG : G.IsBipartite)
    (hm : Fintype.card V + 1 ≤ G.edgeFinset.card) :
    graphPositiveEnergy G > (Fintype.card V : ℝ) + 1 / 16 := by
  rw [graphPositiveEnergy_of_isBipartite G hG, ← attachmentInf_of_isBipartite hG]
  exact attachmentInf_gt_of_isBipartite hG hm

/-- Trees have attachment infimum n − 1. -/
theorem attachmentInf_of_isTree (hG : G.IsTree) :
    attachmentInf G = (Fintype.card V : ℝ) - 1 := by
  rw [attachmentInf_of_isBipartite hG.isBipartite, eq_sub_iff_add_eq]
  exact_mod_cast hG.card_edgeFinset

/-- The ordinary tree row of `tab:rank`. -/
theorem graphPositiveEnergy_of_isTree (hG : G.IsTree) :
    graphPositiveEnergy G = (Fintype.card V : ℝ) - 1 := by
  rw [graphPositiveEnergy_of_isBipartite G hG.isBipartite,
    ← attachmentInf_of_isBipartite hG.isBipartite, attachmentInf_of_isTree hG]

/-- In particular, a bipartite unicyclic graph has positive square energy n. -/
theorem graphPositiveEnergy_eq_card_of_isBipartite (hG : G.IsBipartite)
    (hm : G.edgeFinset.card = Fintype.card V) :
    graphPositiveEnergy G = (Fintype.card V : ℝ) := by
  rw [graphPositiveEnergy_of_isBipartite G hG, hm]

end PositiveSquareEnergy
