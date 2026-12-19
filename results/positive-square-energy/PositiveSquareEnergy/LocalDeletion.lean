module

public import PositiveSquareEnergy.Trial
public import PositiveSquareEnergy.DeletionSums

@[expose] public section

/-!
# Local deletion bound

For each deleted vertex, the loss contains one diagonal residual and both orientations
of every incident block. Retain the pairs internal to U and compare with a second trial
on U, as in the local part of `lem:both`.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*} [DecidableEq V]

/-- A symmetric ordered sum loses two copies of row x when x is deleted. -/
theorem sum_erase_pair_loss (S : Finset V) (f : V → V → ℝ)
    (hs : ∀ u v, f u v = f v u) (x : V) (hx : x ∈ S) :
    (∑ u ∈ S, ∑ v ∈ S.erase u, f u v) =
      2 * (∑ v ∈ S.erase x, f x v) +
        ∑ u ∈ S.erase x, ∑ v ∈ (S.erase x).erase u, f u v := by
  have row (u : V) (hu : u ∈ S.erase x) :
      (∑ v ∈ S.erase u, f u v) = f x u + ∑ v ∈ (S.erase x).erase u, f u v := by
    have hx' : x ∈ S.erase u := mem_erase.mpr ⟨(mem_erase.mp hu).1.symm, hx⟩
    rw [hs x u, erase_right_comm, add_sum_erase _ _ hx']
  rw [← add_sum_erase S _ hx, sum_congr rfl row, sum_add_distrib]
  ring

namespace Realization

variable {G : SimpleGraph V}

/-- Bound the off-diagonal part of the trial by twice the block mass and an edge penalty. -/
theorem sum_local_trial_le [DecidableRel G.Adj] (R : Realization G) (U : Finset V) (h : ℝ) :
    (∑ u ∈ U, ∑ v ∈ U.erase u, (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2) ≤
      2 * (∑ u ∈ U, ∑ v ∈ U.erase u, R.blockNorm u v ^ 2) +
        4 * h ^ 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
  have term (u v : V) :
      (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2 ≤
        2 * R.blockNorm u v ^ 2 + if G.Adj u v then 2 * h ^ 2 else 0 := by
    split
    · linarith [sq_nonneg (R.blockNorm u v - h)]
    · linarith [sq_nonneg (R.blockNorm u v)]
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => term u v).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_adj_erase_induce G U]
  ring

variable [Fintype V]

/-- Split the cost into the part meeting x and the unscaled trial sum on its deletion. -/
theorem cost_eq_erase (R : Realization G) (x : V) :
    R.cost = (R.residual x + 2 * ∑ v ∈ univ.erase x, R.blockNorm x v ^ 2) +
      ((∑ u ∈ univ.erase x, R.residual u) +
        ∑ u ∈ univ.erase x, ∑ v ∈ (univ.erase x).erase u, R.blockNorm u v ^ 2) := by
  have hf (u v : V) : R.blockNorm u v ^ 2 = R.blockNorm v u ^ 2 := by rw [R.blockNorm_comm]
  rw [R.cost_eq_sum, ← add_sum_erase univ R.residual (mem_univ x),
    sum_erase_pair_loss univ _ hf x (mem_univ x)]
  ring

variable [DecidableRel G.Adj]

/-- The deletion trial at h = 0 bounds the loss from below. -/
theorem deletion_loss (R : Realization G) (x : V) :
    R.residual x + 2 * (∑ v ∈ univ.erase x, R.blockNorm x v ^ 2) ≤
      R.cost - attachmentInf (G.induce (↑(univ.erase x) : Set V)) := by
  have ht := R.trial (univ.erase x) 0 le_rfl
  simp only [add_zero, one_pow, one_mul, ite_self] at ht
  rw [le_sub_iff_add_le, R.cost_eq_erase x]
  exact add_le_add le_rfl ht

/-- Combine the unscaled deletions with the separate trial on U before taking the infimum. -/
theorem local_deletion_bound (R : Realization G) (U : Finset V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * attachmentInf (G.induce (U : Set V)) -
        4 * h ^ 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
      ∑ x ∈ U, (R.cost - attachmentInf (G.induce (↑(univ.erase x) : Set V))) := by
  have hrow (x : V) : (∑ v ∈ U.erase x, R.blockNorm x v ^ 2) ≤
      ∑ v ∈ univ.erase x, R.blockNorm x v ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase x (subset_univ U)) fun _ _ _ => sq_nonneg _
  have he := (R.trial U h hh).trans (add_le_add le_rfl (R.sum_local_trial_le U h))
  rw [← add_assoc] at he
  refine (sub_le_iff_le_add.mpr he).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrow x) (by norm_num))).trans (R.deletion_loss x)

end Realization

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The local estimate at every fixed nonnegative trial parameter. -/
theorem attachmentInf_local_deletions_of_nonneg (U : Finset V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * attachmentInf (G.induce (U : Set V)) -
        4 * h ^ 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
      ∑ x ∈ U, (attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V))) := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, le_sub_iff_add_le]
  apply le_mul_attachmentInf_of_forall_cost G (by positivity)
  intro R
  have hl := R.local_deletion_bound U h hh
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, le_sub_iff_add_le] at hl
  exact hl

/-- Equation `eq:local` of `lem:both` holds for every U, including the empty set. -/
theorem attachmentInf_local_deletions (U : Finset V) :
    (16 / 9 : ℝ) * attachmentInf (G.induce (U : Set V)) -
        4 / 9 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
      ∑ x ∈ U, (attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V))) := by
  have hl := attachmentInf_local_deletions_of_nonneg G U (1 / 3) (by norm_num)
  rw [show (1 + (1 / 3 : ℝ)) ^ 2 = 16 / 9 by norm_num,
    show (4 : ℝ) * (1 / 3) ^ 2 = 4 / 9 by norm_num] at hl
  exact hl

end PositiveSquareEnergy
