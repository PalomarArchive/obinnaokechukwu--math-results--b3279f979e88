module

public import GraphSpectrum.Codes

@[expose] public section

/-!
# Packing on cycles

The half-unit witness and edge sum in §6.1 work for every cycle of length
at least five. The closed neighborhoods give the local constants in §6.2.
-/

open Finset SimpleGraph

namespace GraphSpectrum
namespace Cycles

private theorem clique_card_le_two {r : ℕ} (hr : 5 ≤ r) {s : Finset (Fin r)}
    (hs : (cycleGraph r).IsClique s) : s.card ≤ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
  have hn : ¬ (cycleGraph (n + 5)).Adj (x - 1) (x + 1) := by
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add, sub_eq_iff_eq_add',
      sub_add_cancel, add_assoc x, add_assoc x, left_eq_add, add_eq_left]
    exact not_or.mpr ⟨ne_of_beq_false rfl, ne_of_beq_false rfl⟩
  have neighbor {u : Fin (n + 5)} (hu : u ∈ s) (hne : x ≠ u) :
      u = x - 1 ∨ u = x + 1 := by
    have hmem : u ∈ (cycleGraph (n + 5)).neighborSet x := hs hx hu hne
    rwa [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have adj := hs hy hz hyz
  rcases neighbor hy hxy with rfl | rfl <;> rcases neighbor hz hxz with rfl | rfl
  · exact hyz rfl
  · exact hn adj
  · exact hn adj.symm
  · exact hyz rfl

private theorem feasible_half {r : ℕ} (hr : 5 ≤ r) :
    (Graph.cycle r).Feasible (fun _ => 1/2) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  intro s hs
  have hc : (s.card : ℝ) ≤ 2 := by exact_mod_cast clique_card_le_two hr hs
  rw [sum_const, nsmul_eq_mul]
  linarith

private theorem mass_half (r : ℕ) :
    (Graph.cycle r).mass (fun _ => 1/2) = (r : ℝ)/2 := by
  change (∑ _ : Fin r, (1 : ℝ)/2) = _
  simp [nsmul_eq_mul, div_eq_mul_inv]

private theorem mass_le_half {r : ℕ} (hr : 5 ≤ r) {w : (Graph.cycle r).V → ℝ}
    (hw : (Graph.cycle r).Feasible w) : (Graph.cycle r).mass w ≤ (r : ℝ)/2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  change Fin (n + 5) → ℝ at w
  have hedge (x : Fin (n + 5)) : w x + w (x + 1) ≤ 1 := by
    have h : (cycleGraph (n + 5)).Adj x (x + 1) :=
      cycleGraph_adj.mpr (.inr (add_sub_cancel_left x 1))
    have hc : (cycleGraph (n + 5)).IsClique (↑({x, x + 1} : Finset (Fin (n + 5)))) := by
      rw [coe_insert, coe_singleton]
      exact isClique_pair.mpr fun _ => h
    have hpair : ∑ i ∈ ({x, x + 1} : Finset (Fin (n + 5))), w i ≤ 1 := hw.clique _ hc
    rwa [sum_pair h.ne] at hpair
  have hsum := Finset.sum_le_sum (s := univ) (fun x _ => hedge x)
  have hshift : ∑ x : Fin (n + 5), w (x + 1) = ∑ x : Fin (n + 5), w x :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 5))) w
  rw [sum_add_distrib, hshift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  change (∑ x : Fin (n + 5), w x) ≤ ((n + 5 : ℕ) : ℝ) / 2
  linarith

/-- Half a unit per vertex attains the fractional packing bound. -/
theorem packing {r : ℕ} (hr : 5 ≤ r) : (Graph.cycle r).kappa = (r : ℝ)/2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, feasible_half hr, mass_half r⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact mass_le_half hr hw

end Cycles

/-- Total and local parameters of the pentagon's half-unit packing. -/
theorem pentagon_weights :
    (Graph.cycle 5).Feasible (fun _ => 1/2) ∧ (Graph.cycle 5).mass (fun _ => 1/2) = 5/2 ∧
    (Graph.cycle 5).localMass (fun _ => 1/2) = 3/2 ∧ (Graph.cycle 5).degreeMax = 2 := by
  have hc (x : (Graph.cycle 5).V) : ((Graph.cycle 5).closed x).card = 3 := by
    change Fin 5 at x
    let c : Finset (Fin 5) := (Graph.cycle 5).closed x
    have he : c = insert x ((cycleGraph 5).neighborFinset x) := by
      ext y
      have hmem (G : Graph) (u v : G.V) : v ∈ G.closed u ↔ G.conf u v := by
        simp [Graph.closed]
      refine (hmem (Graph.cycle 5) x y).trans ?_
      rw [mem_insert, mem_neighborFinset]
      exact or_congr eq_comm Iff.rfl
    change c.card = 3
    rw [he, card_insert_of_notMem (notMem_neighborFinset_self _ _),
      card_neighborFinset_eq_degree, cycleGraph_degree_three_le (n := 2)]
  let : Nonempty (Graph.cycle 5).V := ⟨(0 : Fin 5)⟩
  refine ⟨Cycles.feasible_half le_rfl, ?_, ?_, ?_⟩
  · simpa using Cycles.mass_half 5
  · norm_num [Graph.localMass, hc, nsmul_eq_mul, Set.range_const]
  · simp [Graph.degreeMax, hc, Set.range_const]

end GraphSpectrum
