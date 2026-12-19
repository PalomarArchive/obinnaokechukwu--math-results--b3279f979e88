module

public import PositiveSquareEnergy.CutRealization

@[expose] public section

/-! # Splitting the base weight across a cut

The retained realization may have different attachments, as in the
two-copy construction. Only its complex base matrix is prescribed.
-/

namespace PositiveSquareEnergy.Realization

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (R : Realization G) {u : V} {U : Finset V}

private theorem sum_induced_pairs (A : Finset V) (f : V → V → ℝ) :
    (∑ x : (A : Set V), ∑ y : (A : Set V), f x.val y.val) =
      ∑ x, ∑ y, if x ∈ A ∧ y ∈ A then f x y else 0 := by
  have hs (g : V → ℝ) : (∑ x : (A : Set V), g x.val) = ∑ x, if x ∈ A then g x else 0 := by
    rw [sum_finset_coe g A, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hs (fun x => ∑ y : (A : Set V), f x y.val)]
  refine sum_congr rfl fun x _ => ?_
  rw [hs (f x)]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The base term in the cost difference for any retained realization with the original base. -/
theorem baseWeight_cut (h : CutSide G u U)
    (S : Realization (G.induce (↑(univ \ U) : Set V)))
    (hs : S.base = R.base.submatrix Subtype.val Subtype.val) :
    R.baseWeight = (R.cutSeparated h).baseWeight + S.baseWeight := by
  unfold baseWeight
  rw [R.cutSeparated_base h, hs, ← add_div]
  simp only [Matrix.submatrix_apply]
  rw [sum_induced_pairs (insert u U) (fun x y => ‖R.base x y‖ ^ 2),
    sum_induced_pairs (univ \ U) (fun x y => ‖R.base x y‖ ^ 2), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hz : R.base x y = 0
  · simp [hz]
  have hne : x ≠ y := by
    rintro rfl
    exact hz (R.zero_diag _)
  have ha : G.Adj x y := (R.support _ _).mpr ⟨hne, hz⟩
  have he : (x ∈ univ \ U ∧ y ∈ univ \ U) ↔ ¬(x ∈ insert u U ∧ y ∈ insert u U) := by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hx, hy⟩ ⟨hu, hv⟩
      exact hne ((hu.resolve_right hx).trans (hv.resolve_right hy).symm)
    · intro hnot
      exact ⟨fun hx => hnot ⟨Or.inr hx, (h.closed x hx y ha).symm⟩,
        fun hy => hnot ⟨(h.closed y hy x ha.symm).symm, Or.inr hy⟩⟩
  by_cases hb : x ∈ insert u U ∧ y ∈ insert u U
  · rw [ite_eq_left hb, ite_eq_right (fun hh => (he.mp hh) hb), add_zero]
  · rw [ite_eq_right hb, ite_eq_left (he.mpr hb), zero_add]

end PositiveSquareEnergy.Realization
