module

public import PositiveSquareEnergy.DeletionSums
public import PositiveSquareEnergy.Trial

@[expose] public section

/-!
# The global deletion inequality

In the global part of `lem:both`, first sum the trials at a common parameter.
The resulting inequality holds uniformly over realizations, so we can pass to
the infimum before choosing the optimal parameter in `eq:global`.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The common-parameter trial sum for any realization. -/
theorem Realization.sum_deletions_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : Realization G) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * (∑ v : V, attachmentInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) *
        (R.cost + 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  refine le_trans ?_ (R.sum_trial_rhs_le h)
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  exact R.trial (univ.erase v) h hh

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pass to the infimum at a fixed h, without assuming attainment. -/
theorem attachmentInf_sum_deletions_le (hn : 3 ≤ Fintype.card V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * (∑ v : V, attachmentInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) *
        (attachmentInf G + 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  have hcard : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  rw [mul_add, ← sub_le_iff_le_add]
  refine le_mul_attachmentInf_of_forall_cost G (by linarith) fun R => ?_
  have ht := R.sum_deletions_le h hh
  rwa [mul_add, ← sub_le_iff_le_add] at ht

/-- The global half of `lem:both`, equation `eq:global`, for every finite base graph. -/
theorem attachmentInf_sum_deletions (hn : 3 ≤ Fintype.card V) (hm : 0 < G.edgeFinset.card) :
    let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
    (∑ v : V, attachmentInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) * (D * attachmentInf G / (D + attachmentInf G)) := by
  intro D
  have hD : 0 < D := by
    have hcard : 2 < (Fintype.card V : ℝ) := by
      exact_mod_cast (show 2 < Fintype.card V from hn)
    exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast hm)) (sub_pos.mpr hcard)
  refine optimize_deletion_bound hD (attachmentInf_nonneg G) ?_
  exact attachmentInf_sum_deletions_le G hn

end PositiveSquareEnergy
