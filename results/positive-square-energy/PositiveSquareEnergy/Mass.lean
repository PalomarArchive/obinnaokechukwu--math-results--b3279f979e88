module

public import PositiveSquareEnergy.Attachments

@[expose] public section

/-!
# Mass of the base and attachments

Summing over the fibers of a realization gives the block decomposition used in
`eq:cost`. Applied to the original matrix, the ordered sum of squared entry norms
gives the factor `2 (M + W)` in the proof of `lem:phase`.
-/

namespace PositiveSquareEnergy.Realization

variable {V : Type*} {G : SimpleGraph V} (R : Realization G)

/-- Summing over all rooted groups counts each full index once. -/
theorem sum_groups [Fintype V] [DecidableEq V] (f : R.Index → ℝ) :
    (∑ u : V, ∑ i : R.Group u, f i) = ∑ i : R.Index, f i := by
  exact Fintype.sum_fiberwise R.group f

/-- Reindex all ordered pairs by their two groups, including pairs within one group. -/
theorem sum_group_pairs [Fintype V] [DecidableEq V] (f : R.Index → R.Index → ℝ) :
    (∑ u : V, ∑ v : V, ∑ i : R.Group u, ∑ j : R.Group v, f i j) =
      ∑ i : R.Index, ∑ j : R.Index, f i j := by
  rw [← R.sum_groups (fun i => ∑ j, f i j)]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => R.sum_groups (f i)

/-- In distinct groups, only the entry between roots can contribute. -/
theorem sum_group_norm_sq [DecidableEq V] (u v : V) (huv : u ≠ v) :
    (∑ i : R.Group u, ∑ j : R.Group v, ‖R.matrix i j‖ ^ 2) =
      ‖R.base u v‖ ^ 2 := by
  let ru : R.Group u := ⟨R.root u, R.group_root u⟩
  let rv : R.Group v := ⟨R.root v, R.group_root v⟩
  have onlyRoots (i : R.Group u) (j : R.Group v) (hn : R.matrix i j ≠ 0) :
      i = ru ∧ j = rv := by
    obtain ⟨hi, hj⟩ := R.cross i j (by rw [i.property, j.property]; exact huv) hn
    rw [i.property] at hi
    rw [j.property] at hj
    exact ⟨Subtype.ext hi, Subtype.ext hj⟩
  rw [Finset.sum_eq_single_of_mem ru (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem rv (Finset.mem_univ _)]
    · rfl
    · intro j _ hne
      have hz : R.matrix ru j = 0 := Classical.byContradiction fun hn => hne (onlyRoots ru j hn).2
      simp [hz]
  · intro i _ hne
    refine Finset.sum_eq_zero ?_
    intro j _
    have hz : R.matrix i j = 0 := Classical.byContradiction fun hn => hne (onlyRoots i j hn).1
    simp [hz]

/-- The full ordered sum counts each base and attachment edge twice. -/
theorem sum_matrix_norm_sq [Fintype V] [DecidableEq V] :
    (∑ i : R.Index, ∑ j : R.Index, ‖R.matrix i j‖ ^ 2) =
      2 * (R.baseWeight + R.attachmentWeight) := by
  have block (u v : V) :
      (∑ i : R.Group u, ∑ j : R.Group v, ‖R.matrix i j‖ ^ 2) =
        ‖R.base u v‖ ^ 2 + if v = u then 2 * R.attachmentWeightAt u else 0 := by
    by_cases huv : u = v
    · subst v
      have hz : R.base u u = 0 := R.zero_diag _
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, ite_eq_left rfl, attachmentWeightAt]
      ring
    · simp [Ne.symm huv, R.sum_group_norm_sq u v huv]
  rw [← R.sum_group_pairs (fun i j => ‖R.matrix i j‖ ^ 2)]
  simp_rw [block, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [baseWeight, attachmentWeight, ← Finset.mul_sum]
  ring

/-- The modulus condition in `eq:hyp` gives at least one unit of mass per base edge. -/
theorem card_edgeFinset_le_baseWeight [Fintype V] [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) ≤ R.baseWeight := by
  have row (u : V) : (G.degree u : ℝ) ≤ ∑ v, ‖R.base u v‖ ^ 2 := by
    calc
      _ = ∑ _v ∈ G.neighborFinset u, (1 : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ v ∈ G.neighborFinset u, ‖R.base u v‖ ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro v hv
        exact one_le_pow₀ (R.edgeBound u v ((G.mem_neighborFinset u v).mp hv))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have degrees : (∑ u, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  unfold baseWeight
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm, ← degrees]
  exact Finset.sum_le_sum fun u _ => row u

end PositiveSquareEnergy.Realization
