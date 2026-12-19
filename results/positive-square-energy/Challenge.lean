module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-! Exact statement surface for Positive square energy above the unicyclic threshold. -/

namespace PositiveSquareEnergy

open SimpleGraph Finset

universe u

section SpectralDefinitions

variable {V : Type*}

/-- In §1 the support graph records exactly the nonzero off-diagonal entries. -/
def HasSupport (A : Matrix V V ℂ) (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v ↔ u ≠ v ∧ A u v ≠ 0

/-- The modulus bound in `eq:hyp`. -/
def EdgeBound (A : Matrix V V ℂ) (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → 1 ≤ ‖A u v‖

/-- The triangle product condition in `eq:hyp`, including zero real part. -/
def TriangleCondition (A : Matrix V V ℂ) (G : SimpleGraph V) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → 0 ≤ (A u v * A v w * A w u).re

variable [Fintype V] [DecidableEq V]

/-- The sum of squares of the positive eigenvalues of a Hermitian matrix. -/
noncomputable def positiveEnergy (A : Matrix V V ℂ) (hA : A.IsHermitian) : ℝ :=
  ∑ i : V, if 0 < hA.eigenvalues i then hA.eigenvalues i ^ 2 else 0

/-- The sum of squares of the negative eigenvalues of a Hermitian matrix. -/
noncomputable def negativeEnergy (A : Matrix V V ℂ) (hA : A.IsHermitian) : ℝ :=
  ∑ i : V, if hA.eigenvalues i < 0 then hA.eigenvalues i ^ 2 else 0

/-- Ordinary graph energy `s⁺(G)` in §1. -/
noncomputable def graphPositiveEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  positiveEnergy (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)

/-- Ordinary graph energy `s⁻(G)` in §1. -/
noncomputable def graphNegativeEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  negativeEnergy (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)

end SpectralDefinitions

section Attachments

variable {V : Type u}

/-- A realization of a base graph as in §2. The bipartite graph contains just the
internal edges of all groups. Its components need not contain roots. -/
structure Realization (G : SimpleGraph V) where
  Index : Type u
  [fintype : Fintype Index]
  [decidableEq : DecidableEq Index]
  group : Index → V
  root : V → Index
  group_root (v : V) : group (root v) = v
  matrix : Matrix Index Index ℂ
  hermitian : matrix.IsHermitian
  zero_diag (i : Index) : matrix i i = 0
  support : HasSupport (matrix.submatrix root root) G
  edgeBound : EdgeBound (matrix.submatrix root root) G
  triangleCondition : TriangleCondition (matrix.submatrix root root) G
  cross (i j : Index) : group i ≠ group j → matrix i j ≠ 0 →
    i = root (group i) ∧ j = root (group j)
  bipartite : (SimpleGraph.fromRel fun i j => group i = group j ∧ matrix i j ≠ 0).IsBipartite

attribute [instance] Realization.fintype Realization.decidableEq

namespace Realization

variable {G : SimpleGraph V} (R : Realization G)

/-- The weighted base matrix A on the distinguished roots. -/
def base : Matrix V V ℂ := R.matrix.submatrix R.root R.root

/-- The rooted group Iᵥ, including its root and any disconnected components. -/
abbrev Group (v : V) := {i : R.Index // R.group i = v}

/-- Base mass M. The two orientations of each edge have equal squared modulus. -/
noncomputable def baseWeight [Fintype V] : ℝ :=
  (∑ u : V, ∑ v : V, ‖R.base u v‖ ^ 2) / 2

/-- Attachment mass Wᵥ, counting each undirected internal edge once. -/
noncomputable def attachmentWeightAt [DecidableEq V] (v : V) : ℝ :=
  (∑ i : R.Group v, ∑ j : R.Group v, ‖R.matrix i j‖ ^ 2) / 2

variable [Fintype V] [DecidableEq V]

/-- Total attachment mass W. -/
noncomputable def attachmentWeight : ℝ := ∑ v : V, R.attachmentWeightAt v

/-- Net cost F_G(L) after subtracting the attachment mass. -/
noncomputable def cost : ℝ := positiveEnergy R.matrix R.hermitian - R.attachmentWeight

end Realization

/-- The real infimum f(G) over all finite realizations, with arbitrary admissible base weights. -/
noncomputable def attachmentInf [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  ⨅ R : Realization G, R.cost

end Attachments

/-- `thm:ordinary` for all finite connected simple graphs with at least `n + 1` edges. -/
def OrdinaryGap : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → Fintype.card V + 1 ≤ G.edgeFinset.card →
      graphPositiveEnergy G > (Fintype.card V : ℝ) + 1 / 16

/-- `thm:hermitian` with both conditions of `eq:hyp` on the exact support graph. -/
def HermitianGap : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Matrix V V ℂ) (hA : A.IsHermitian),
    (∀ v, A v v = 0) → HasSupport A G → G.Connected → Fintype.card V + 1 ≤ G.edgeFinset.card →
      EdgeBound A G → TriangleCondition A G →
        positiveEnergy A hA > (Fintype.card V : ℝ) + 1 / 16

/-- The stronger strict gap `eq:strong` for the attachment infimum. -/
def StrongGap : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → Fintype.card V + 1 ≤ G.edgeFinset.card →
      attachmentInf G > (Fintype.card V : ℝ) + 1 / 16





/-- The pentagon deficit used in the odd rank-one row. -/
noncomputable def pentagonDeficit : ℝ := Real.sqrt 5 - 2

section Ordinary

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]




end Ordinary

section ArbitraryPhases

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableEq V]


end ArbitraryPhases

section RandicDefinitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Square root of the product of endpoint degrees. -/
noncomputable def edgeDegreeRoot : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => Real.sqrt ((G.degree i : ℝ) * G.degree j),
    fun _ _ => congrArg Real.sqrt (mul_comm _ _)⟩

/-- The Randić index, counted over unordered edges. -/
noncomputable def randicIndex : ℝ := ∑ e ∈ G.edgeFinset, 1 / edgeDegreeRoot G e

end RandicDefinitions

section Ratio

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]



end Ratio

section BipartiteSupport

variable {V : Type*} (G : SimpleGraph V)

/-- Nonisolated vertices induce a complete bipartite graph with both parts nonempty. -/
def HasCompleteBipartiteSupport : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
    Nonempty (G.induce {v | ¬G.IsIsolated v} ≃g completeBipartiteGraph (Fin r) (Fin s))

end BipartiteSupport

section TriangleFree

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]




end TriangleFree

section CycleDefinitions

variable {V : Type*}

/-- Represent a simple cycle by its unordered edge set. -/
def IsCycleEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V)) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.edgeSet = E

/-- Exactly two distinct undirected simple cycles; the condition is not merely cycle rank two. -/
def ExactlyTwoCycles (G : SimpleGraph V) : Prop :=
  ∃ E F : Set (Sym2 V), E ≠ F ∧ ∀ C, IsCycleEdgeSet G C ↔ C = E ∨ C = F

end CycleDefinitions

namespace ExactlyTwoCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


end ExactlyTwoCycles

/-- Gaps over all finite connected graphs with exactly two undirected simple cycles. -/
def twoCycleGaps : Set ℝ :=
  {x | ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), G.Connected ∧ ExactlyTwoCycles G ∧
        graphPositiveEnergy G - (Fintype.card V : ℝ) = x}

/-- Gaps over all finite connected graphs of cycle rank at least two. -/
def rankAtLeastTwoGaps : Set ℝ :=
  {x | ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), G.Connected ∧ Fintype.card V + 1 ≤ G.edgeFinset.card ∧
        graphPositiveEnergy G - (Fintype.card V : ℝ) = x}

/-- The full-class infimum; its exact value is not determined. -/
noncomputable def ordinaryGapInf : ℝ := sInf rankAtLeastTwoGaps.{u}



/-- Strict attachment-infimum bound for connected bases with at least n + 1 edges. -/
theorem strongGap : StrongGap.{u} := by
  sorry

/-- Zero-diagonal Hermitian bound on exact connected support, including both edge and triangle conditions. -/
theorem hermitianGap : HermitianGap.{u} := by
  sorry

/-- Strict ordinary adjacency bound above the unicyclic threshold. -/
theorem ordinaryGap : OrdinaryGap.{u} := by
  sorry

section Ordinary

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Tree, unicyclic length classes, and higher rank, with their exact strictness. -/
theorem ordinary_rank_table (hc : G.Connected) :
    (G.edgeFinset.card + 1 - Fintype.card V = 0 →
      G.IsTree ∧ graphPositiveEnergy G = (Fintype.card V : ℝ) - 1) ∧
    (G.edgeFinset.card + 1 - Fintype.card V = 1 →
      (∃ (x : V) (p : G.Walk x x), p.IsCycle) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle →
        (p.length % 4 = 1 → (Fintype.card V : ℝ) - pentagonDeficit ≤ graphPositiveEnergy G ∧
          graphPositiveEnergy G < (Fintype.card V : ℝ)) ∧
        (Even p.length → graphPositiveEnergy G = (Fintype.card V : ℝ)) ∧
        (p.length % 4 = 3 → graphPositiveEnergy G > (Fintype.card V : ℝ))) ∧
    (2 ≤ G.edgeFinset.card + 1 - Fintype.card V →
      graphPositiveEnergy G > (Fintype.card V : ℝ) + 1 / 16) := by
  sorry

/-- Energy equals order exactly for connected bipartite unicyclic graphs. -/
theorem graphPositiveEnergy_eq_card_iff (hc : G.Connected) :
    graphPositiveEnergy G = (Fintype.card V : ℝ) ↔
      G.IsBipartite ∧ G.edgeFinset.card = Fintype.card V := by
  sorry

/-- Connected ordinary graphs containing a triangle have strict energy above their order. -/
theorem graphPositiveEnergy_gt_card_of_triangle (hc : G.Connected)
    (ht : ∃ T : Finset V, G.IsNClique 3 T) :
    graphPositiveEnergy G > (Fintype.card V : ℝ) := by
  sorry

end Ordinary

section ArbitraryPhases

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableEq V]

/-- Both energies are at least order minus one on connected exact support without a triangle constraint. -/
theorem min_energy_ge_card_sub_one (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (hz : ∀ v, A v v = 0) (hs : HasSupport A G) (hc : G.Connected) (hw : EdgeBound A G) :
    (Fintype.card V : ℝ) - 1 ≤ min (positiveEnergy A hA) (negativeEnergy A hA) := by
  sorry

end ArbitraryPhases

section Ratio

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Both Randić ratio endpoints and their path and complete-graph equality cases, for order at least three. -/
theorem randic_ratio (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) ≤
        Real.sqrt (graphPositiveEnergy G) / randicIndex G ∧
    Real.sqrt (graphPositiveEnergy G) / randicIndex G ≤
        2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ∧
    (2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) =
        Real.sqrt (graphPositiveEnergy G) / randicIndex G ↔
          Nonempty (pathGraph (Fintype.card V) ≃g G)) ∧
    (Real.sqrt (graphPositiveEnergy G) / randicIndex G =
        2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ↔ G = ⊤) := by
  sorry

/-- The order-two exception to the lower Randić ratio bound. -/
theorem randic_ratio_complete_two :
    Real.sqrt (graphPositiveEnergy (⊤ : SimpleGraph (Fin 2))) / randicIndex (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      1 < 2 / (2 * Real.sqrt 2 - 1) := by
  sorry

end Ratio

section TriangleFree

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- Both quantities vanish at edge count zero, including the empty graph. -/
theorem triangleFree_edgeless (hm : G.edgeFinset.card = 0) :
    graphPositiveEnergy G = 0 ∧ randicIndex G = 0 := by
  sorry

/-- Energy square root does not exceed the Randić index on a finite triangle-free graph. -/
theorem triangleFree (hf : G.CliqueFree 3) :
    Real.sqrt (graphPositiveEnergy G) ≤ randicIndex G := by
  sorry

/-- At positive edge count the equality criterion is complete bipartite nonisolated support. -/
theorem triangleFree_eq_iff (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) = randicIndex G ↔ HasCompleteBipartiteSupport G := by
  sorry

end TriangleFree

namespace ExactlyTwoCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every connected ordinary graph with exactly two simple cycles has strict gap above 5 minus twice the square root of 5. -/
theorem gap_gt (h : ExactlyTwoCycles G) (hc : G.Connected) :
    5 - 2 * Real.sqrt 5 < graphPositiveEnergy G - (Fintype.card V : ℝ) := by
  sorry

end ExactlyTwoCycles

/-- The unattained sharp infimum for the exactly-two-simple-cycles subclass. -/
theorem sInf_twoCycleGaps : sInf twoCycleGaps.{u} = 5 - 2 * Real.sqrt 5 := by
  sorry

/-- Only the lower and upper bounds are proved for the full class. -/
theorem ordinaryGapInf_bounds :
    1 / 16 ≤ ordinaryGapInf.{u} ∧ ordinaryGapInf.{u} ≤ 5 - 2 * Real.sqrt 5 := by
  sorry

end PositiveSquareEnergy
