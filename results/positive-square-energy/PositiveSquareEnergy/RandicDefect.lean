module

public import PositiveSquareEnergy.EdgeSums
public import PositiveSquareEnergy.Randic

@[expose] public section

/-! # The Randić index defect

The degree charges in `eq:defect` count every vertex with positive
degree exactly once. For positive regular degree all edge defects vanish.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The squared difference of the reciprocal square roots of the endpoint degrees. -/
noncomputable def edgeDegreeDefect : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (1 / Real.sqrt (G.degree i : ℝ) - 1 / Real.sqrt (G.degree j : ℝ)) ^ 2,
    fun _ _ => sub_sq_comm _ _⟩

theorem edgeDegreeDefect_mk (u v : V) : edgeDegreeDefect G s(u, v) =
    (1 / Real.sqrt (G.degree u : ℝ) - 1 / Real.sqrt (G.degree v : ℝ)) ^ 2 := by
  rfl

theorem edgeDegreeDefect_nonneg (e : Sym2 V) : 0 ≤ edgeDegreeDefect G e := by
  obtain ⟨u, v⟩ := e
  rw [edgeDegreeDefect_mk]
  exact sq_nonneg _

theorem randic_defect (h : ∀ v, ¬G.IsIsolated v) :
    (Fintype.card V : ℝ) - 2 * randicIndex G =
      ∑ e ∈ G.edgeFinset, edgeDegreeDefect G e := by
  have hsum := sum_edges_add_eq_sum_degree_mul G fun i => 1 / (G.degree i : ℝ)
  have hone (i : V) : (G.degree i : ℝ) * (1 / (G.degree i : ℝ)) = 1 := by
    rw [mul_one_div, div_self (Nat.cast_pos.mpr ((G.degree_pos i).mpr (h i))).ne']
  simp_rw [hone] at hsum
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [← hsum, randicIndex, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨u, v⟩ := e
  change 1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ) -
    2 * (1 / edgeDegreeRoot G s(u, v)) = edgeDegreeDefect G s(u, v)
  rw [edgeDegreeRoot_mk, edgeDegreeDefect_mk, Real.sqrt_mul (by positivity), sub_sq,
    div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [one_div, mul_inv_rev]
  ring

theorem twice_randicIndex_le_card (h : ∀ v, ¬G.IsIsolated v) :
    2 * randicIndex G ≤ (Fintype.card V : ℝ) := by
  apply sub_nonneg.mp
  rw [randic_defect G h]
  exact sum_nonneg fun e _ => edgeDegreeDefect_nonneg G e

theorem twice_randicIndex_eq_card_of_regular {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    2 * randicIndex G = (Fintype.card V : ℝ) := by
  have h (v : V) : ¬G.IsIsolated v := (G.degree_pos v).mp (by rw [hreg v]; exact hk)
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [randic_defect G h]
  refine sum_eq_zero fun e _ => ?_
  obtain ⟨u, v⟩ := e
  simp [edgeDegreeDefect_mk, hreg u, hreg v]

end PositiveSquareEnergy
