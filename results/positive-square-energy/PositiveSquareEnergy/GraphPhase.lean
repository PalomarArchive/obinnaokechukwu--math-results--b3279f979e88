module

public import PositiveSquareEnergy.PhaseDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! # Phase and determinant of an ordinary graph

The real phase keeps its normalization at infinity, including when the
determinant splits over disconnected induced sides.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix MeasureTheory Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two disjoint sides, with their original vertex labels. -/
def partitionEquiv (L R : Finset V) (hd : Disjoint L R) (hu : L ∪ R = univ) : ↥L ⊕ ↥R ≃ V :=
  (Equiv.Finset.union L R hd).trans (Equiv.subtypeUnivEquiv fun i => by rw [hu]; exact mem_univ i)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of arctangents of the ordinary adjacency eigenvalues divided by t. -/
noncomputable def graphPhase : ℝ → ℝ := phase (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)

/-- The determinant of tI + iA for the ordinary adjacency matrix. -/
noncomputable def graphPhaseDet (t : ℝ) : ℂ := (phaseMatrix (G.adjMatrix ℂ) t).det

theorem continuousOn_graphPhase : ContinuousOn (graphPhase G) (Set.Ioi 0) := by
  exact continuousOn_phase _ _

theorem tendsto_graphPhase_atTop : Tendsto (graphPhase G) atTop (𝓝 0) := by
  exact tendsto_phase_atTop _ _

theorem graphPhaseDet_ne_zero {t : ℝ} (ht : 0 < t) : graphPhaseDet G t ≠ 0 := by
  exact det_phaseMatrix_ne_zero _ (G.isHermitian_adjMatrix ℂ) ht

theorem graphPhaseDet_eq_norm_mul_exp {t : ℝ} (ht : 0 < t) :
    graphPhaseDet G t = (‖graphPhaseDet G t‖ : ℂ) * Complex.exp ((graphPhase G t : ℂ) * Complex.I) := by
  exact det_phaseMatrix_eq_norm_mul_exp _ (G.isHermitian_adjMatrix ℂ) ht

theorem integrableOn_mul_graphPhase :
    IntegrableOn (fun t => t * graphPhase G t) (Set.Ioi 0) := by
  exact integrableOn_mul_phase _ (G.isHermitian_adjMatrix ℂ) (by simp [Matrix.trace])

theorem graphPositiveEnergy_eq_edges_sub_integral :
    graphPositiveEnergy G = (G.edgeFinset.card : ℝ) -
      2 / Real.pi * ∫ t in Set.Ioi (0 : ℝ), t * graphPhase G t := by
  have hπ : 2 / Real.pi * (-Real.pi / 4) = -(1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [graphPhase, integral_mul_phase _ _ (by simp [Matrix.trace]), ← mul_assoc, hπ]
  change graphPositiveEnergy G = _ - _ * (graphPositiveEnergy G - graphNegativeEnergy G)
  linarith only [graph_energy_sum G]

theorem graphPhase_eq_zero_of_isBipartite (hb : G.IsBipartite) (t : ℝ) :
    graphPhase G t = 0 := by
  obtain ⟨c⟩ := hb
  apply phase_eq_zero_of_bipartite _ (G.isHermitian_adjMatrix ℂ) c _ t
  exact fun _ _ hij => c.valid (by simpa using hij)

theorem graphPhaseDet_pos_of_isAcyclic (ha : G.IsAcyclic) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ graphPhaseDet G t = (r : ℂ) := by
  refine ⟨‖graphPhaseDet G t‖, norm_pos_iff.mpr (graphPhaseDet_ne_zero G ht), ?_⟩
  conv_lhs => rw [graphPhaseDet_eq_norm_mul_exp G ht,
    graphPhase_eq_zero_of_isBipartite G ha.isBipartite]
  simp

variable (L R : Finset V) (hd : Disjoint L R) (hu : L ∪ R = univ)
  (hs : ∀ x ∈ L, ∀ y ∈ R, ¬G.Adj x y)

include hd hu hs in
theorem graphPhaseDet_of_partition (t : ℝ) :
    graphPhaseDet G t = graphPhaseDet (G.induce (L : Set V)) t *
      graphPhaseDet (G.induce (R : Set V)) t := by
  let e := partitionEquiv L R hd hu
  have hne (i : L) (j : R) : i.val ≠ j.val := by
    intro he
    exact Finset.disjoint_left.mp hd i.prop (he.symm ▸ j.prop)
  have he : (phaseMatrix (G.adjMatrix ℂ) t).submatrix e e =
      fromBlocks (phaseMatrix ((G.induce (L : Set V)).adjMatrix ℂ) t) 0 0
        (phaseMatrix ((G.induce (R : Set V)).adjMatrix ℂ) t) := by
    ext (i | i) (j | j)
    · change phaseMatrix (G.adjMatrix ℂ) t i.val j.val =
        phaseMatrix ((G.induce (L : Set V)).adjMatrix ℂ) t i j
      simp only [phaseMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
      rfl
    · change phaseMatrix (G.adjMatrix ℂ) t i.val j.val = 0
      simp [phaseMatrix, hne i j, adjMatrix_apply, hs _ i.prop _ j.prop]
    · change phaseMatrix (G.adjMatrix ℂ) t i.val j.val = 0
      simp [phaseMatrix, (hne j i).symm, adjMatrix_apply,
        mt Adj.symm (hs _ j.prop _ i.prop)]
    · change phaseMatrix (G.adjMatrix ℂ) t i.val j.val =
        phaseMatrix ((G.induce (R : Set V)).adjMatrix ℂ) t i j
      simp only [phaseMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
      rfl
  rw [graphPhaseDet, ← det_submatrix_equiv_self e, he, det_fromBlocks_zero₂₁]
  rfl

include hd hu hs in
theorem graphPhase_of_partition {t : ℝ} (ht : 0 < t) :
    graphPhase G t = graphPhase (G.induce (L : Set V)) t +
      graphPhase (G.induce (R : Set V)) t := by
  let K := G.induce (L : Set V)
  let H := G.induce (R : Set V)
  refine phase_eq_of_continuousOn_arg _ (G.isHermitian_adjMatrix ℂ)
    (θ := fun u => graphPhase K u + graphPhase H u)
    ((continuousOn_graphPhase K).add (continuousOn_graphPhase H))
    (by simpa only [add_zero] using (tendsto_graphPhase_atTop K).add (tendsto_graphPhase_atTop H))
    ?_ ht
  intro u hu'
  change graphPhaseDet G u = (‖graphPhaseDet G u‖ : ℂ) * _
  rw [graphPhaseDet_of_partition G L R hd hu hs, norm_mul, Complex.ofReal_mul,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  change graphPhaseDet K u * graphPhaseDet H u = _
  conv_lhs => rw [graphPhaseDet_eq_norm_mul_exp K hu', graphPhaseDet_eq_norm_mul_exp H hu']
  dsimp [K, H]
  ring

end PositiveSquareEnergy
