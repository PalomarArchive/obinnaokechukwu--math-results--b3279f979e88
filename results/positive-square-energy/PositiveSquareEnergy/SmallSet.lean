module

public import PositiveSquareEnergy.LocalDeletion
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Connected sets with strictly small deletion losses

The local estimate excludes a connected four-vertex induced subset as soon as
the set contains no triangle. The last implication records the triangle lower
bound from `cor:unicyclic` as an explicit hypothesis.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A connected induced graph contains a connected induced graph of every smaller positive order. -/
theorem exists_connected_induce_subset_card (U : Finset V)
    (hc : (G.induce (U : Set V)).Connected) (n : ℕ) (hn : 0 < n) (hle : n ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧ S.card = n ∧ (G.induce (S : Set V)).Connected := by
  classical
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · obtain ⟨x⟩ := hc.nonempty
      refine ⟨{x.val}, singleton_subset_iff.mpr x.property, by simp [hk], ?_⟩
      rw [coe_singleton]
      exact Connected.of_subsingleton
    obtain ⟨S, hSU, hcard, hconn⟩ := ih (by omega) (by omega)
    obtain ⟨x⟩ := hconn.nonempty
    obtain ⟨y, hy, hyS⟩ := exists_mem_notMem_of_card_lt_card (show S.card < U.card by omega)
    obtain ⟨p⟩ := hc ⟨x.val, hSU x.property⟩ ⟨y, hy⟩
    obtain ⟨d, _, dh, dh'⟩ := p.exists_boundary_dart {z | z.val ∈ S} x.property hyS
    refine ⟨insert d.snd.val S, insert_subset d.snd.property hSU, ?_, ?_⟩
    · rw [card_insert_of_notMem dh', hcard]
    · rw [coe_insert, ← Set.singleton_union]
      exact connected_induce_union Preconnected.of_subsingleton hconn.preconnected
        (Set.mem_singleton _) dh d.adj.symm

/-- In order at most four, a connected triangle-free graph admits a two-colouring. -/
theorem isBipartite_of_cliqueFree_three_of_card_le_four [Fintype V] (hc : G.Connected)
    (hf : G.CliqueFree 3) (hn : Fintype.card V ≤ 4) : G.IsBipartite := by
  classical
  by_cases ht : G.IsTree
  · exact ht.isBipartite
  have hm : Fintype.card V ≤ G.edgeFinset.card := by
    have he := hc.card_vert_le_card_edgeSet_add_one
    rw [isTree_iff_connected_and_card, and_iff_right hc] at ht
    simp only [Nat.card_eq_fintype_card, ← edgeFinset_card] at ht he
    omega
  have hd : ∃ v, 2 ≤ G.degree v := by
    by_contra! h
    have hv := hc.nonempty
    have hp := Fintype.card_pos (α := V)
    have hs : (∑ v, G.degree v) ≤ ∑ _ : V, 1 := sum_le_sum fun v _ => by have := h v; omega
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul, mul_one] at hs
    omega
  obtain ⟨v, hv⟩ := hd
  refine ⟨⟨fun x => if G.Adj v x then 1 else 0, ?_⟩⟩
  intro x y hxy
  change (if G.Adj v x then (1 : Fin 2) else 0) ≠ (if G.Adj v y then 1 else 0)
  by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
  · exact (hf {v, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)).elim
  · simp [hx, hy]
  · simp [hx, hy]
  · have hxv : x ≠ v := fun e => hy (e ▸ hxy)
    have hyv : y ≠ v := fun e => hx (e ▸ hxy.symm)
    have hv' : v ∉ G.neighborFinset v := by simp
    have hx' : x ∉ insert v (G.neighborFinset v) := by simp [hxv, hx]
    have hy' : y ∉ insert x (insert v (G.neighborFinset v)) := by simp [hxy.ne.symm, hyv, hy]
    have hcard := card_le_univ (insert y (insert x (insert v (G.neighborFinset v))))
    rw [card_insert_of_notMem hy', card_insert_of_notMem hx', card_insert_of_notMem hv',
      G.card_neighborFinset_eq_degree] at hcard
    omega

private theorem card_induce_vertices (S : Finset V) :
    Fintype.card (S : Set V) = S.card :=
  Fintype.card_coe S

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Sum the strict inequalities on a nonempty set and use `eq:local`. -/
theorem local_lt_card_of_strict (U : Finset V) (hu : U.Nonempty)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1) :
    (16 / 9 : ℝ) * attachmentInf (G.induce (U : Set V)) -
        4 / 9 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) < U.card := by
  apply lt_of_le_of_lt (attachmentInf_local_deletions G U)
  have hsum := sum_lt_sum_of_nonempty hu hs
  simpa only [sum_const, nsmul_eq_mul, mul_one] using hsum

/-- On a bipartite induced graph, strict losses force the tree equality and the size bound. -/
theorem smallSet_of_isBipartite (U : Finset V) (hu : U.Nonempty)
    (hc : (G.induce (U : Set V)).Connected)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1)
    (hb : (G.induce (U : Set V)).IsBipartite) :
    (G.induce (U : Set V)).IsTree ∧ U.card ≤ 3 := by
  have h := local_lt_card_of_strict G U hu hs
  rw [attachmentInf_of_isBipartite hb] at h
  have hc' := hc.card_vert_le_card_edgeSet_add_one
  rw [isTree_iff_connected_and_card, and_iff_right hc]
  have hm : 4 * (G.induce (U : Set V)).edgeFinset.card < 3 * U.card := by
    have hr : 4 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) < 3 * U.card := by linarith
    exact_mod_cast hr
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card, card_induce_vertices] at hc' ⊢
  omega

/-- The triangle bound in `cor:unicyclic` precludes a triangle inside a strict-loss set. -/
theorem cliqueFreeOn_of_strict_of_triangle_bound (U : Finset V)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1)
    (ht : ∀ T ⊆ U, G.IsNClique 3 T → 3 ≤ attachmentInf (G.induce (T : Set V))) :
    G.CliqueFreeOn (U : Set V) 3 := by
  intro T hTU hcl
  have hT : T.Nonempty := card_pos.mp (by rw [hcl.card_eq]; decide)
  have h := local_lt_card_of_strict G T hT (fun x hx => hs x (hTU hx))
  have hbound := ht T hTU hcl
  have he := card_edgeFinset_le_card_choose_two (G := G.induce (T : Set V))
  rw [card_induce_vertices, hcl.card_eq] at he
  rw [hcl.card_eq] at h
  have he' : ((G.induce (T : Set V)).edgeFinset.card : ℝ) ≤ 3 := by
    exact_mod_cast (show (G.induce (T : Set V)).edgeFinset.card ≤ 3 from he)
  linarith

/-- The triangle-free case of `lem:smallset` follows by examining at most four vertices. -/
theorem smallSet_of_cliqueFreeOn (U : Finset V) (hu : U.Nonempty)
    (hc : (G.induce (U : Set V)).Connected)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1)
    (hf : G.CliqueFreeOn (U : Set V) 3) :
    (G.induce (U : Set V)).IsTree ∧ U.card ≤ 3 := by
  have small (S : Finset V) (hSU : S ⊆ U) (hne : S.Nonempty) (hS : (G.induce (S : Set V)).Connected)
      (hn : S.card ≤ 4) : (G.induce (S : Set V)).IsTree ∧ S.card ≤ 3 := by
    apply smallSet_of_isBipartite G S hne hS (fun x hx => hs x (hSU hx))
    apply isBipartite_of_cliqueFree_three_of_card_le_four _ hS
    · exact (G.cliqueFree_induce_iff _ _).mpr (CliqueFreeOn.subset G hSU hf)
    · rwa [card_induce_vertices]
  have hn : U.card < 4 := by
    by_contra! h
    obtain ⟨S, hSU, he, hS⟩ := exists_connected_induce_subset_card G U hc 4 (by decide) h
    have hne : S.Nonempty := card_pos.mp (by omega)
    have := (small S hSU hne hS he.le).2
    omega
  exact small U (by rfl) hu hc hn.le

/-- Reduction of `lem:smallset` to the lower bound on induced triangles inside U. -/
theorem smallSet_of_triangle_bound (U : Finset V) (hu : U.Nonempty)
    (hc : (G.induce (U : Set V)).Connected)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1)
    (ht : ∀ T ⊆ U, G.IsNClique 3 T → 3 ≤ attachmentInf (G.induce (T : Set V))) :
    (G.induce (U : Set V)).IsTree ∧ U.card ≤ 3 := by
  exact smallSet_of_cliqueFreeOn G U hu hc hs (cliqueFreeOn_of_strict_of_triangle_bound G U hs ht)

end PositiveSquareEnergy
