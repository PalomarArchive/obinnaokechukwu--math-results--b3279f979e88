module

public import PositiveSquareEnergy.Cost

@[expose] public section

/-!
# Absorbing a leaf

For `eq:leaf`, reassign the leaf group to its unique neighbour without changing
the full matrix. The base mass lost is exactly the attachment mass gained.
-/

namespace PositiveSquareEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Realization

def moveLeaf (v u : V) (hne : u ≠ v) (x : V) : ↑(Finset.univ.erase v) :=
  if h : x = v then ⟨u, by simp [hne]⟩ else ⟨x, by simp [h]⟩

omit [Fintype V] [DecidableEq V] in
private theorem adjacent_groups (R : Realization G) {i j : R.Index}
    (h : R.group i ≠ R.group j) (hn : R.matrix i j ≠ 0) :
    G.Adj (R.group i) (R.group j) := by
  obtain ⟨hi, hj⟩ := R.cross i j h hn
  refine (R.support _ _).mpr ⟨h, ?_⟩
  change R.matrix (R.root (R.group i)) (R.root (R.group j)) ≠ 0
  rwa [← hi, ← hj]

theorem moveLeaf_cross (R : Realization G) (v u : V) (hvu : G.Adj v u)
    (honly : ∀ w, G.Adj v w → w = u) (i j : R.Index)
    (hd : moveLeaf v u hvu.ne.symm (R.group i) ≠ moveLeaf v u hvu.ne.symm (R.group j))
    (hn : R.matrix i j ≠ 0) :
    i = R.root (moveLeaf v u hvu.ne.symm (R.group i)).val ∧
      j = R.root (moveLeaf v u hvu.ne.symm (R.group j)).val := by
  have hne : R.group i ≠ R.group j := fun h => hd (congrArg _ h)
  obtain ⟨hi, hj⟩ := R.cross i j hne hn
  have ha := R.adjacent_groups hne hn
  have hvi : R.group i ≠ v := by
    intro hv
    have hu : R.group j = u := honly _ (hv ▸ ha)
    apply hd
    simp [hv, hu, moveLeaf, hvu.ne.symm]
  have hvj : R.group j ≠ v := by
    intro hv
    have hu : R.group i = u := honly _ (hv ▸ ha.symm)
    apply hd
    simp [hv, hu, moveLeaf, hvu.ne.symm]
  simpa [moveLeaf, hvi, hvj] using And.intro hi hj

theorem moveLeaf_bipartite (R : Realization G) (v u : V) (hvu : G.Adj v u)
    (honly : ∀ w, G.Adj v w → w = u) :
    (SimpleGraph.fromRel fun i j =>
      moveLeaf v u hvu.ne.symm (R.group i) = moveLeaf v u hvu.ne.symm (R.group j) ∧
        R.matrix i j ≠ 0).IsBipartite := by
  obtain ⟨c⟩ := R.bipartite
  obtain ⟨a, ha⟩ := exists_ne (c (R.root u))
  let swap (w : V) : Equiv.Perm (Fin 2) :=
    if w = v then Equiv.swap (c (R.root v)) a else Equiv.refl _
  let d (i : R.Index) := swap (R.group i) (c i)
  have sep : d (R.root v) ≠ d (R.root u) := by
    simpa [d, swap, R.group_root, hvu.ne.symm] using ha
  have valid (i j : R.Index) (hne : i ≠ j)
      (heq : moveLeaf v u hvu.ne.symm (R.group i) = moveLeaf v u hvu.ne.symm (R.group j))
      (hn : R.matrix i j ≠ 0) : d i ≠ d j := by
    by_cases h : R.group i = R.group j
    · have hc : c i ≠ c j := c.valid ⟨hne, Or.inl ⟨h, hn⟩⟩
      unfold d
      rw [h]
      exact (swap _).injective.ne hc
    obtain ⟨hi, hj⟩ := R.cross i j h hn
    have adj := R.adjacent_groups h hn
    by_cases hvi : R.group i = v
    · have hu : R.group j = u := honly _ (hvi ▸ adj)
      rw [hvi] at hi
      rw [hu] at hj
      rwa [hi, hj]
    have hvj : R.group j = v := by
      by_contra hne'
      apply h
      simpa [moveLeaf, hvi, hne'] using congrArg Subtype.val heq
    have hu : R.group i = u := honly _ (hvj ▸ adj.symm)
    rw [hu] at hi
    rw [hvj] at hj
    rw [hi, hj]
    exact sep.symm
  refine ⟨⟨d, ?_⟩⟩
  rintro i j ⟨hne, ⟨heq, hn⟩ | ⟨heq, hn⟩⟩
  · exact valid i j hne heq hn
  · exact (valid j i hne.symm heq hn).symm

/-- Move the leaf v and its entire group into the group of the sole neighbour u. -/
noncomputable def absorbLeaf (R : Realization G) (v u : V)
    (hvu : G.Adj v u) (honly : ∀ w, G.Adj v w → w = u) :
    Realization (G.induce (↑(Finset.univ.erase v) : Set V)) where
  Index := R.Index
  group i := moveLeaf v u hvu.ne.symm (R.group i)
  root x := R.root x.val
  group_root x := by
    have hx : x.val ≠ v := (Finset.mem_erase.mp x.property).1
    simp [moveLeaf, R.group_root, hx]
  matrix := R.matrix
  hermitian := R.hermitian
  zero_diag := R.zero_diag
  support := by
    intro x y
    rw [SimpleGraph.induce_adj, R.support]
    exact and_congr (not_congr Subtype.val_inj) Iff.rfl
  edgeBound := fun x y h => R.edgeBound x.val y.val h
  triangleCondition := fun x y z => R.triangleCondition x.val y.val z.val
  cross := moveLeaf_cross R v u hvu honly
  bipartite := moveLeaf_bipartite R v u hvu honly

variable (R : Realization G) (v u : V) (hvu : G.Adj v u) (honly : ∀ w, G.Adj v w → w = u)

/-- Absorption changes only the grouping and base vertex type. -/
theorem absorbLeaf_matrix : (R.absorbLeaf v u hvu honly).matrix = R.matrix := rfl

/-- The two removed orientations contribute one squared edge modulus to M. -/
theorem absorbLeaf_baseWeight :
    R.baseWeight = (R.absorbLeaf v u hvu honly).baseWeight + ‖R.base v u‖ ^ 2 := by
  let S := Finset.univ.erase v
  let f (x y : V) := ‖R.base x y‖ ^ 2
  have row : (∑ y, f v y) = f v u := by
    refine Finset.sum_eq_single_of_mem u (Finset.mem_univ _) ?_
    intro y _ hy
    have hz : R.base v y = 0 := by
      by_contra hn
      have hne : v ≠ y := by
        rintro rfl
        exact hn (R.zero_diag _)
      exact hy (honly y ((R.support v y).mpr ⟨hne, hn⟩))
    simp [f, hz]
  have col : (∑ x ∈ S, f x v) = f v u := by
    have symm (x : V) : f x v = f v x := by
      have h : star (R.base v x) = R.base x v := (R.hermitian.submatrix R.root).apply x v
      simp only [f, ← h, norm_star]
    have hz : f v v = 0 := by
      have h : R.base v v = 0 := R.zero_diag _
      simp [f, h]
    simp_rw [symm]
    have split := Finset.add_sum_erase Finset.univ (f v) (Finset.mem_univ v)
    rw [hz, zero_add, row] at split
    exact split
  have sub : (R.absorbLeaf v u hvu honly).baseWeight =
      (∑ x ∈ S, ∑ y ∈ S, f x y) / 2 := by
    change (∑ x : S, ∑ y : S, f x y) / 2 = _
    simp_rw [Finset.sum_coe_sort]
    exact congrArg (fun z : ℝ => z / 2) (Finset.sum_coe_sort S (fun x => ∑ y ∈ S, f x y))
  have split (x : V) : (∑ y, f x y) = f x v + ∑ y ∈ S, f x y :=
    (Finset.add_sum_erase Finset.univ (f x) (Finset.mem_univ v)).symm
  rw [sub]
  change (∑ x, ∑ y, f x y) / 2 = _ + f v u
  rw [← Finset.add_sum_erase Finset.univ (fun x => ∑ y, f x y) (Finset.mem_univ v), row]
  simp_rw [split]
  rw [Finset.sum_add_distrib, col]
  ring

/-- The edge between the two old roots contributes the exact increase in W. -/
theorem absorbLeaf_attachmentWeight :
    (R.absorbLeaf v u hvu honly).attachmentWeight =
      R.attachmentWeight + ‖R.base v u‖ ^ 2 := by
  have hs := (R.absorbLeaf v u hvu honly).sum_matrix_norm_sq
  change (∑ i, ∑ j, ‖R.matrix i j‖ ^ 2) = _ at hs
  rw [R.sum_matrix_norm_sq, R.absorbLeaf_baseWeight v u hvu honly] at hs
  linarith

/-- The original net cost exceeds the new one by the squared modulus of vu. -/
theorem absorbLeaf_cost :
    R.cost = (R.absorbLeaf v u hvu honly).cost + ‖R.base v u‖ ^ 2 := by
  rw [cost, cost, R.absorbLeaf_attachmentWeight v u hvu honly]
  change _ = positiveEnergy R.matrix R.hermitian - _ + _
  ring

end Realization

/-- Equation `eq:leaf` for any graph with a vertex of degree one. -/
theorem attachmentInf_leaf [DecidableRel G.Adj] (v : V) (hv : G.degree v = 1) :
    1 + attachmentInf (G.induce (↑(Finset.univ.erase v) : Set V)) ≤ attachmentInf G := by
  obtain ⟨u, hvu, honly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have : Nonempty (Realization G) := realization_nonempty G
  refine le_ciInf fun R => ?_
  rw [R.absorbLeaf_cost v u hvu honly, add_comm]
  exact add_le_add (R.absorbLeaf v u hvu honly).attachmentInf_le
    (one_le_pow₀ (R.edgeBound v u hvu))

end PositiveSquareEnergy
