module

public import PositiveSquareEnergy.PhaseWitness
public import PositiveSquareEnergy.CutSide
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-!
# Splitting arbitrary-phase witnesses at a cut

Project the Gram vectors onto the span of one open side and its orthogonal
complement. All off-diagonal entries within a side survive and the two
new shared diagonal entries add to the original one.
-/

namespace PositiveSquareEnergy

open Finset Matrix
open scoped MatrixOrder RealInnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

namespace PhaseWitness

variable (Z : PhaseWitness G)

section Gram

variable [Fintype V]

/-- A real Euclidean Gram family for every feasible matrix. -/
theorem exists_gram :
    ∃ v : V → EuclideanSpace ℝ V, gram ℝ v = Z.matrix := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp Z.posSemidef.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => B j i), ?_⟩
  rw [hB]
  ext i j
  rw [gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- Projecting onto a space containing every nonshared vector changes only the shared diagonal. -/
theorem exists_projected (u : V) (S : Finset V) (hu : u ∈ S)
    (v : V → EuclideanSpace ℝ V) (hv : gram ℝ v = Z.matrix)
    (K : Submodule ℝ (EuclideanSpace ℝ V)) (hk : ∀ i ∈ S, i ≠ u → v i ∈ K) :
    ∃ W : PhaseWitness (G.induce (S : Set V)),
      W.matrix = gram ℝ (fun i : S => K.starProjection (v i.val)) ∧
      (∀ i j : S, i.val ≠ u ∨ j.val ≠ u → W.matrix i j = Z.matrix i.val j.val) ∧
      W.matrix ⟨u, hu⟩ ⟨u, hu⟩ = ‖K.starProjection (v u)‖ ^ 2 := by
  let w : S → EuclideanSpace ℝ V := fun i => K.starProjection (v i.val)
  have he (i j : S) (h : i.val ≠ u ∨ j.val ≠ u) :
      gram ℝ w i j = Z.matrix i.val j.val := by
    rw [← hv, gram_apply, gram_apply]
    dsimp [w]
    rcases h with hi | hj
    · rw [← K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
        (K.starProjection_apply_mem _), Submodule.starProjection_eq_self_iff.mpr (hk _ i.prop hi)]
    · rw [K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
        (K.starProjection_apply_mem _), Submodule.starProjection_eq_self_iff.mpr (hk _ j.prop hj)]
  have hoff (i j : S) (hne : i ≠ j) : i.val ≠ u ∨ j.val ≠ u := by
    by_cases hi : i.val = u
    · exact Or.inr fun hj => hne (Subtype.ext (hi.trans hj.symm))
    exact Or.inl hi
  have hn (i j : S) : 0 ≤ gram ℝ w i j := by
    by_cases h : i = j
    · subst j
      rw [gram_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    rw [he i j (hoff i j h)]
    exact Z.entry_nonneg _ _
  have hz (i j : S) (hij : i ≠ j) (ha : ¬G.Adj i.val j.val) : gram ℝ w i j = 0 := by
    rw [he i j (hoff i j hij)]
    exact Z.nonedge _ _ (fun h => hij (Subtype.ext h)) ha
  refine ⟨⟨gram ℝ w, Matrix.posSemidef_gram ℝ w, hn, hz⟩, rfl, he, ?_⟩
  exact real_inner_self_eq_norm_sq (K.starProjection (v u))

end Gram

variable [DecidableEq V] [DecidableRel G.Adj]

theorem cost_restricted (u : V) (S : Finset V) (hu : u ∈ S)
    (W : PhaseWitness (G.induce (S : Set V)))
    (hw : ∀ i j : S, i.val ≠ u ∨ j.val ≠ u → W.matrix i j = Z.matrix i.val j.val) :
    W.cost + Z.matrix u u =
      W.matrix ⟨u, hu⟩ ⟨u, hu⟩ + (∑ i ∈ S, Z.matrix i i) +
        ∑ i ∈ S, ∑ j ∈ S, Z.defect i j ^ 2 := by
  let r : S := ⟨u, hu⟩
  have hdiag : W.matrix.trace + Z.matrix u u =
      W.matrix r r + ∑ i ∈ S, Z.matrix i i := by
    rw [Matrix.trace, ← sum_finset_coe (fun i => Z.matrix i i) S]
    change (∑ i : S, W.matrix i i) + Z.matrix u u =
      W.matrix r r + ∑ i : S, Z.matrix i.val i.val
    have he : (∑ i ∈ univ.erase r, W.matrix i i) =
        ∑ i ∈ univ.erase r, Z.matrix i.val i.val := by
      exact sum_congr rfl fun i hi => hw i i (Or.inl fun h =>
        (mem_erase.mp hi).1 (Subtype.ext h))
    rw [← add_sum_erase _ (fun i : S => W.matrix i i) (mem_univ r),
      ← add_sum_erase _ (fun i : S => Z.matrix i.val i.val) (mem_univ r), he]
    change W.matrix r r + _ + Z.matrix u u = W.matrix r r + (Z.matrix u u + _)
    ring
  have hdef (i j : S) : W.defect i j = Z.defect i.val j.val := by
    by_cases h : G.Adj i.val j.val
    · have he : i.val ≠ u ∨ j.val ≠ u := by
        by_cases hi : i.val = u
        · exact Or.inr fun hj => h.ne (hi.trans hj.symm)
        exact Or.inl hi
      simp [defect, h, hw i j he]
    · simp [defect, h]
  rw [cost, add_right_comm, hdiag]
  simp_rw [hdef]
  congr 1
  rw [← sum_finset_coe (fun i => ∑ j ∈ S, Z.defect i j ^ 2) S]
  exact sum_congr rfl fun i _ => sum_finset_coe (fun j => Z.defect i.val j ^ 2) S

variable [Fintype V] {u : V} {U : Finset V}

theorem defects_cut (h : CutSide G u U) :
    (∑ i ∈ insert u U, ∑ j ∈ insert u U, Z.defect i j ^ 2) +
      (∑ i ∈ univ \ U, ∑ j ∈ univ \ U, Z.defect i j ^ 2) =
        ∑ i, ∑ j, Z.defect i j ^ 2 := by
  have expand (S : Finset V) : (∑ i ∈ S, ∑ j ∈ S, Z.defect i j ^ 2) =
      ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then Z.defect i j ^ 2 else 0 := by
    have aux (f : V → ℝ) : (∑ i ∈ S, f i) = ∑ i, if i ∈ S then f i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [aux (fun i => ∑ j ∈ S, Z.defect i j ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    rw [aux (fun j => Z.defect i j ^ 2)]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [expand, expand, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases ha : G.Adj i j
  · by_cases hi : i ∈ U
    · have hj : j ∈ insert u U := mem_insert.mpr (h.closed i hi j ha).symm
      simp [hi, hj]
    by_cases hj : j ∈ U
    · have hi' : i ∈ insert u U := mem_insert.mpr (h.closed j hj i ha.symm).symm
      simp [hj, hi']
    have hne : ¬(i = u ∧ j = u) := fun he => ha.ne (he.1.trans he.2.symm)
    simp [hi, hj, hne]
  · simp [defect, ha]

/-- Orthogonal projection splits each feasible cost exactly between the two sides. -/
theorem exists_cut (h : CutSide G u U) :
    ∃ (W : PhaseWitness (G.induce (↑(insert u U) : Set V)))
      (Y : PhaseWitness (G.induce (↑(univ \ U) : Set V))),
        W.cost + Y.cost = Z.cost := by
  obtain ⟨v, hv⟩ := Z.exists_gram
  let K := Submodule.span ℝ (v '' (U : Set V))
  have hk (i : V) (hi : i ∈ insert u U) (hne : i ≠ u) : v i ∈ K :=
    Submodule.subset_span ⟨i, (mem_insert.mp hi).resolve_left hne, rfl⟩
  have ho (j : V) (hj : j ∈ univ \ U) (hne : j ≠ u) : v j ∈ Kᗮ := by
    have hj' := (mem_sdiff.mp hj).2
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      change gram ℝ v i j = 0
      rw [hv]
      exact Z.nonedge i j (fun he => hj' (he ▸ hi)) (h.not_adj hi hj' hne)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  obtain ⟨W, _, hw, hdw⟩ := Z.exists_projected u _ (mem_insert_self u U) v hv K hk
  obtain ⟨Y, _, hy, hdy⟩ := Z.exists_projected u _ h.mem_exterior v hv Kᗮ ho
  refine ⟨W, Y, ?_⟩
  have hW := Z.cost_restricted u _ (mem_insert_self u U) W hw
  have hY := Z.cost_restricted u _ h.mem_exterior Y hy
  have hp : Z.matrix u u = ‖K.starProjection (v u)‖ ^ 2 + ‖Kᗮ.starProjection (v u)‖ ^ 2 := by
    rw [← hv, gram_apply, real_inner_self_eq_norm_sq]
    exact Submodule.norm_sq_eq_add_norm_sq_starProjection _ K
  have union : insert u U ∪ (univ \ U) = univ := by
    ext i
    by_cases hi : i ∈ U <;> simp [hi]
  have hs := sum_union_inter (s₁ := insert u U) (s₂ := univ \ U) (f := fun i => Z.matrix i i)
  rw [union, h.inter, sum_singleton] at hs
  change W.cost + Y.cost = (∑ i, Z.matrix i i) + ∑ i, ∑ j, Z.defect i j ^ 2
  linarith only [hW, hY, hdw, hdy, hp, hs, Z.defects_cut h]

end PhaseWitness

/-- The graph infimum is superadditive across the two induced sides of the cut. -/
theorem phaseInf_cut [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u : V} {U : Finset V} (h : CutSide G u U) :
    phaseInf (G.induce (↑(insert u U) : Set V)) +
      phaseInf (G.induce (↑(univ \ U) : Set V)) ≤ phaseInf G := by
  have := phaseWitness_nonempty G
  refine le_ciInf fun Z => ?_
  obtain ⟨W, Y, he⟩ := Z.exists_cut h
  exact (add_le_add W.phaseInf_le Y.phaseInf_le).trans_eq he

end PositiveSquareEnergy
