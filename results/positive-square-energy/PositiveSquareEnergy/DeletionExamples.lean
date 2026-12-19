module

public import PositiveSquareEnergy.CompleteSpectrum
public import PositiveSquareEnergy.Minimal
public import PositiveSquareEnergy.PathLeaves

@[expose] public section

/-!
# Leaf, rescaling and diamond examples

The example of a leaf uses the ordinary adjacency matrices of a single edge
and its induced one-vertex deletion. The diamond can have any finite label type.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

/-- Deleting a leaf of the single edge changes every adjacency eigenvalue. -/
theorem leaf_deletion_disjoint_spectra :
    let G := (⊤ : SimpleGraph (Fin 2))
    let H := G.induce (↑(univ.erase (0 : Fin 2)) : Set (Fin 2))
    G.degree 0 = 1 ∧ Disjoint (Set.range (G.isHermitian_adjMatrix ℂ).eigenvalues)
      (Set.range (H.isHermitian_adjMatrix ℂ).eigenvalues) := by
  intro G H
  have hdeg : G.degree 0 = 1 := by
    simpa only [Fintype.card_fin] using complete_graph_degree (0 : Fin 2)
  have hG (i : Fin 2) : (G.isHermitian_adjMatrix ℂ).eigenvalues i ≠ 0 := by
    obtain ⟨j, hj, h⟩ := adjEigenvalues_complete (Fin 2)
    rcases eq_or_ne i j with rfl | he
    · exact hj.trans_ne (by norm_num)
    · exact (h i he).trans_ne (neg_ne_zero.mpr one_ne_zero)
  have hH (j) : (H.isHermitian_adjMatrix ℂ).eigenvalues j = 0 := by
    have hc := card_vertices_erase_add_one (0 : Fin 2)
    rw [Fintype.card_fin] at hc
    have hsum := sum_eigenvalues_eq_zero _ (H.isHermitian_adjMatrix ℂ) (by simp [Matrix.trace])
    rw [Fintype.sum_eq_single j] at hsum
    · exact hsum
    · intro k hk
      exact (hk (Fintype.card_le_one_iff.mp (Nat.le_of_succ_le_succ hc.le) k j)).elim
  refine ⟨hdeg, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact hG i (hj.symm.trans (hH j))

/-- Without the trial increment, rescaling any unit edge violates the modulus bound. -/
theorem norm_scaled_unit_lt_one {z : ℂ} (hz : ‖z‖ = 1) {h : ℝ} (hh : 0 < h) :
    ‖(1 + h)⁻¹ • z‖ < 1 := by
  rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hh)

/-- Erasing any cubic vertex of the diamond leaves the three-vertex path. -/
theorem path_iso_of_diamond_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V = 4)
    (hm : G.edgeFinset.card = 5) (v : V) (hv : G.degree v = 3) :
    Nonempty (pathGraph 3 ≃g G.induce (↑(univ.erase v) : Set V)) := by
  let S : Set V := ↑(univ.erase v)
  let H := G.induce S
  have hn' : Fintype.card S = 3 := by
    have h : Fintype.card S + 1 = 4 := (card_vertices_erase_add_one v).trans hn
    omega
  have hm' : H.edgeFinset.card = 2 := by
    have h : H.edgeFinset.card + G.degree v = 5 := (card_edges_erase_add_degree G v).trans hm
    omega
  have hd (x : S) : H.degree x ≤ 2 := by
    have := H.degree_lt_card_verts x
    omega
  have hex : ∃ x, 2 ≤ H.degree x := by
    by_contra! h
    have hs : ∑ x, H.degree x ≤ ∑ _ : S, 1 :=
      sum_le_sum fun x _ => Nat.le_of_lt_succ (h x)
    rw [H.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at hs
    omega
  obtain ⟨x, hx⟩ := hex
  have hu : H.IsUniversal x := by
    rw [← H.degree_eq_card_sub_one, hn']
    exact le_antisymm (hd x) hx
  have ht : H.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨Connected.of_isUniversal hu, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hm', hn']
  have hl := (leafCount_eq_two_iff_degree_le_two ht hn'.ge).mpr hd
  have hp := path_iso_of_isTree_of_leafCount_le_two ht hn'.ge hl.le
  rw [hn'] at hp
  exact hp

end PositiveSquareEnergy
