module

public import PositiveSquareEnergy.DeletionSums
public import PositiveSquareEnergy.PhaseWitness

@[expose] public section

/-!
# Global deletion for arbitrary phases

A scaled principal submatrix is a trial witness on the induced graph.
The ordered-pair estimate in the global part of `lem:both` applies to
diagonal entries and the defects of present edges.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace PhaseWitness

variable {G : SimpleGraph V} (Z : PhaseWitness G)

/-- The restriction divided by (1+h)², used at h ≥ 0. -/
noncomputable def scaledRestrict (S : Finset V) (h : ℝ) : PhaseWitness (G.induce (S : Set V)) where
  matrix := ((1+h)⁻¹ ^ 2) • Z.matrix.submatrix Subtype.val Subtype.val
  posSemidef := (Z.posSemidef.submatrix _).smul (sq_nonneg _)
  entry_nonneg i j := mul_nonneg (sq_nonneg _) (Z.entry_nonneg _ _)
  nonedge i j hne hn := by
    have hzero := Z.nonedge i.val j.val (fun he => hne (Subtype.ext he)) hn
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, hzero, mul_zero]

variable [DecidableRel G.Adj]

omit [DecidableEq V] [Fintype V] in
theorem scaledRestrict_defect_le (S : Finset V) (h : ℝ) (hh : 0 ≤ h) (i j : S) :
    (1 + h) * (Z.scaledRestrict S h).defect i j ≤
      Z.defect i.val j.val + if G.Adj i.val j.val then h else 0 := by
  have hp : 0 < 1 + h := by linarith
  by_cases he : G.Adj i.val j.val
  · have hadj : (G.induce (S : Set V)).Adj i j := he
    rw [defect, ite_eq_left hadj, defect, ite_eq_left he, ite_eq_left he]
    change (1 + h) * max (1 - Real.sqrt ((1+h)⁻¹ ^ 2 * Z.matrix i.val j.val)) 0 ≤ _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hp.le), mul_comm,
      max_mul_of_nonneg _ _ hp.le, zero_mul]
    apply max_le
    · have hi : (1 - (1+h)⁻¹ * √(Z.matrix i.val j.val)) * (1+h) =
          1 - √(Z.matrix i.val j.val) + h := by field_simp; ring
      rw [hi]
      exact add_le_add_left (le_max_left _ _) _
    · exact add_nonneg (le_max_right _ _) hh
  · simp [defect, he]

omit [Fintype V] in
/-- The scaled trial bound on every induced subgraph, with ordered distinct pairs. -/
theorem trial (S : Finset V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * phaseInf (G.induce (S : Set V)) ≤
      (∑ i ∈ S, Z.matrix i i) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, (Z.defect i j + if G.Adj i j then h else 0) ^ 2 := by
  have hp : 0 < 1+h := by linarith
  let g (i j : V) := (Z.defect i j + if G.Adj i j then h else 0) ^ 2
  refine (mul_le_mul_of_nonneg_left (Z.scaledRestrict S h).phaseInf_le (sq_nonneg _)).trans ?_
  rw [cost, mul_add]
  apply add_le_add
  · rw [Matrix.trace, mul_sum, ← sum_finset_coe (fun i => Z.matrix i i) S]
    apply sum_le_sum
    intro i _
    change (1+h)^2 * ((1+h)⁻¹ ^ 2 * Z.matrix i.val i.val) ≤ Z.matrix i.val i.val
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]
  · rw [mul_sum, ← sum_finset_coe (fun i => ∑ j ∈ S.erase i, g i j) S]
    apply sum_le_sum
    intro i _
    have hz : g i.val i.val = 0 := by simp [g, defect_self]
    rw [sum_erase S hz, ← sum_finset_coe (g i.val) S, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hp.le ((Z.scaledRestrict S h).defect_nonneg i j))
      (Z.scaledRestrict_defect_le S h hh i j) _

theorem sum_deletions_le (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * (∑ v : V, phaseInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) *
        (Z.cost + 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  rw [Z.cost_eq_sum]
  refine le_trans ?_ (sum_trial_rhs_le G (fun i => Z.matrix i i) Z.defect h)
  rw [mul_sum]
  exact sum_le_sum fun v _ => Z.trial (univ.erase v) h hh

end PhaseWitness

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem phaseInf_sum_deletions_le (hn : 3 ≤ Fintype.card V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * (∑ v : V, phaseInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) *
        (phaseInf G + 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) * h ^ 2) := by
  have hcard : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  rw [mul_add, ← sub_le_iff_le_add]
  refine le_mul_phaseInf_of_forall_cost G (by linarith) fun Z => ?_
  have ht := Z.sum_deletions_le h hh
  rwa [mul_add, ← sub_le_iff_le_add] at ht

/-- The arbitrary-phase analogue of the global bound in `lem:both`. -/
theorem phaseInf_sum_deletions (hn : 3 ≤ Fintype.card V) (hm : 0 < G.edgeFinset.card) :
    let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
    (∑ v : V, phaseInf (G.induce (↑(univ.erase v) : Set V))) ≤
      ((Fintype.card V : ℝ) - 1) * (D * phaseInf G / (D + phaseInf G)) := by
  intro D
  have hD : 0 < D := by
    have hcard : 2 < (Fintype.card V : ℝ) := by
      exact_mod_cast (show 2 < Fintype.card V from hn)
    exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast hm)) (sub_pos.mpr hcard)
  refine optimize_deletion_bound hD (phaseInf_nonneg G) ?_
  exact phaseInf_sum_deletions_le G hn

end PositiveSquareEnergy
