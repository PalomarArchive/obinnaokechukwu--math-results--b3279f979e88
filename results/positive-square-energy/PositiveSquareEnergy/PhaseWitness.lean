module

public import PositiveSquareEnergy.Basic

@[expose] public section

/-!
# The graph relaxation for arbitrary phases

The auxiliary infimum f₀ in the arbitrary-phases argument is over all real
positive semidefinite matrices which are entrywise nonnegative and vanish
at distinct nonadjacent pairs. Both orientations of an edge contribute.
-/

namespace PositiveSquareEnergy

open Finset

variable {V : Type*}

/-- An admissible real symmetric matrix for the infimum f₀. -/
structure PhaseWitness (G : SimpleGraph V) where
  matrix : Matrix V V ℝ
  posSemidef : matrix.PosSemidef
  entry_nonneg : ∀ i j, 0 ≤ matrix i j
  nonedge : ∀ i j, i ≠ j → ¬G.Adj i j → matrix i j = 0

theorem phaseWitness_nonempty (G : SimpleGraph V) : Nonempty (PhaseWitness G) := by
  exact ⟨⟨0, Matrix.PosSemidef.zero, fun _ _ => le_rfl, fun _ _ _ _ => rfl⟩⟩

namespace PhaseWitness

variable {G : SimpleGraph V} (Z : PhaseWitness G)

theorem symmetric (i j : V) : Z.matrix i j = Z.matrix j i := by
  simpa only [star_trivial] using Z.posSemidef.isHermitian.apply j i

variable [DecidableRel G.Adj]

/-- The positive-part edge defect, extended by zero off the support graph. -/
noncomputable def defect (i j : V) : ℝ :=
  if G.Adj i j then max (1 - Real.sqrt (Z.matrix i j)) 0 else 0

theorem defect_nonneg (i j : V) : 0 ≤ Z.defect i j := by
  unfold defect
  split <;> simp

theorem defect_comm (i j : V) : Z.defect i j = Z.defect j i := by
  have h : G.Adj i j ↔ G.Adj j i := G.adj_comm i j
  simp only [defect, Z.symmetric i j, h]

theorem defect_self (i : V) : Z.defect i i = 0 := by
  simp [defect]

variable [Fintype V]

/-- The trace and twice the sum of the squared defects over unordered edges. -/
noncomputable def cost : ℝ :=
  Z.matrix.trace + ∑ i, ∑ j, Z.defect i j ^ 2

theorem cost_eq_sum [DecidableEq V] :
    Z.cost = (∑ i, Z.matrix i i) + ∑ i, ∑ j ∈ univ.erase i, Z.defect i j ^ 2 := by
  rw [cost, Matrix.trace]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact (sum_erase univ (f := fun j => Z.defect i j ^ 2) (a := i) (by simp [Z.defect_self])).symm

theorem cost_nonneg : 0 ≤ Z.cost := by
  refine add_nonneg (sum_nonneg fun i _ => Z.entry_nonneg i i) ?_
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end PhaseWitness

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The auxiliary graph value f₀ for arbitrary phases. -/
noncomputable def phaseInf : ℝ := ⨅ Z : PhaseWitness G, Z.cost

theorem bddBelow_phaseCost : BddBelow (Set.range (fun Z : PhaseWitness G => Z.cost)) := by
  exact ⟨0, by rintro _ ⟨Z, rfl⟩; exact Z.cost_nonneg⟩

theorem PhaseWitness.phaseInf_le {G : SimpleGraph V} [DecidableRel G.Adj] (Z : PhaseWitness G) :
    phaseInf G ≤ Z.cost := by
  exact ciInf_le (bddBelow_phaseCost G) Z

theorem phaseInf_nonneg : 0 ≤ phaseInf G := by
  have := phaseWitness_nonempty G
  exact le_ciInf fun Z => Z.cost_nonneg

theorem le_mul_phaseInf_of_forall_cost {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ Z : PhaseWitness G, b ≤ a * Z.cost) : b ≤ a * phaseInf G := by
  have hne := phaseWitness_nonempty G
  rcases ha.eq_or_lt with he | hp
  · simpa [← he] using h hne.some
  · rw [← div_le_iff₀' hp]
    exact le_ciInf fun Z => (div_le_iff₀' hp).mpr (h Z)

end PositiveSquareEnergy
