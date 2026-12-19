module

public import PositiveSquareEnergy.Mass
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! # Sums on the two orientations of an edge

Darts give both an adjacency-filtered sum and an unordered-edge sum.
Specializing the ordered function yields degree charges and the exact
once-per-edge base mass of a realization.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*}

private theorem base_sq_symmetric {G : SimpleGraph V} (R : Realization G) (i j : V) :
    ‖R.base i j‖ ^ 2 = ‖R.base j i‖ ^ 2 := by
  have he : star (R.base j i) = R.base i j := (R.hermitian.submatrix R.root).apply _ _
  rw [← he, norm_star]

/-- The squared modulus of the base entry, independent of edge orientation. -/
noncomputable def Realization.baseEdgeWeight {G : SimpleGraph V} (R : Realization G) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => ‖R.base i j‖ ^ 2, by exact base_sq_symmetric R⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_darts_eq_sum_adj (f : V → V → ℝ) :
    (∑ d : G.Dart, f d.fst d.snd) =
      ∑ u, ∑ v, if G.Adj u v then f u v else 0 := by
  classical
  rw [← sum_fiberwise univ (fun d : G.Dart => d.fst)]
  refine sum_congr rfl fun u _ => ?_
  rw [G.dart_fst_fiber, sum_image (G.dartOfNeighborSet_injective u).injOn, ← sum_filter]
  exact (sum_subtype (p := fun v => v ∈ G.neighborSet u)
    (F := inferInstance) (univ.filter (G.Adj u)) (by simp) (f u)).symm

/-- Each unordered edge receives the sum of the values for its two orientations. -/
theorem sum_adj_eq_sum_edges (f : V → V → ℝ) :
    (∑ u, ∑ v, if G.Adj u v then f u v else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => f i j + f j i, fun _ _ => add_comm _ _⟩ e := by
  classical
  have hm : ∀ d ∈ (univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
    fun d _ => mem_edgeFinset.mpr d.edge_mem
  rw [← sum_darts_eq_sum_adj, ← sum_fiberwise_of_maps_to (g := Dart.edge) hm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨x, y⟩ := e
  let d : G.Dart := ⟨(x, y), mem_edgeFinset.mp he⟩
  change (∑ b : G.Dart with b.edge = d.edge, f b.fst b.snd) = _
  rw [d.edge_fiber, sum_pair d.symm_ne.symm]
  rfl

theorem sum_adj_eq_twice_sum_edges (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ u, ∑ v, if G.Adj u v then f u v else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  rw [sum_adj_eq_sum_edges, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨x, y⟩ := e
  change f x y + f y x = 2 * f x y
  rw [hf y x, two_mul]

theorem sum_edges_add_eq_sum_degree_mul (f : V → ℝ) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => f i + f j, fun _ _ => add_comm _ _⟩ e) =
      ∑ i, (G.degree i : ℝ) * f i := by
  rw [← sum_adj_eq_sum_edges G (fun i _ => f i)]
  refine sum_congr rfl fun i _ => ?_
  rw [G.degree_eq_sum_if_adj i, Finset.sum_mul]
  simp

variable {G}

/-- The base mass in the attachment functional counts every edge exactly once. -/
theorem Realization.baseWeight_eq_sum_edges (R : Realization G) :
    R.baseWeight = ∑ e ∈ G.edgeFinset, R.baseEdgeWeight e := by
  have hor (x y : V) : (if G.Adj x y then ‖R.base x y‖ ^ 2 else 0) = ‖R.base x y‖ ^ 2 := by
    by_cases ha : G.Adj x y
    · exact ite_eq_left ha
    rw [ite_eq_right ha]
    have hz : R.base x y = 0 := by
      by_cases he : x = y
      · subst y
        exact R.zero_diag _
      by_contra hn
      exact ha ((R.support _ _).mpr ⟨he, hn⟩)
    simp [hz]
  have he := sum_adj_eq_twice_sum_edges G (fun i j => ‖R.base i j‖ ^ 2) (base_sq_symmetric R)
  simp_rw [hor] at he
  unfold Realization.baseWeight
  rw [he]
  exact mul_div_cancel_left₀ _ (by norm_num)

end PositiveSquareEnergy
