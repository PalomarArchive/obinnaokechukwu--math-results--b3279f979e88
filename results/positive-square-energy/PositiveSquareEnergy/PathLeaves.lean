module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Leaves and the path equality case

These are the graph facts used after `eq:defect` in the lower bound
of `thm:ratio`. The tree degree sum counts the leaves. When there are
only two, a simple path joining them must cover the tree.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- The number of vertices of degree one. -/
def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (univ.filter fun v => G.degree v = 1).card

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_le_degree_of_adj_leaf (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 1) : 2 ≤ G.degree y := by
  classical
  have : Nontrivial (↑({x}ᶜ : Set V)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hxcard : Fintype.card (↑({x} : Set V)) = 1 := Fintype.card_unique
    rw [Fintype.card_compl_set, hxcard]
    omega)
  obtain ⟨z, hz⟩ := (hc.induce_compl_singleton_of_degree_eq_one hx).preconnected
    |>.exists_adj_of_nontrivial ⟨y, hxy.ne.symm⟩
  rw [← card_neighborSet_eq_degree]
  refine Fintype.one_lt_card_iff_nontrivial.mpr ?_
  exact ⟨⟨⟨x, hxy.symm⟩, ⟨z.val, hz⟩, fun e => z.property (congrArg Subtype.val e).symm⟩⟩

theorem two_le_leafCount_of_isTree (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 ≤ leafCount G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hne, hx, hy⟩ := ht.exists_ne_and_degree_eq_one
  have hsub : ({x, y} : Finset V) ⊆ univ.filter (fun v => G.degree v = 1) := by
    simp [insert_subset_iff, singleton_subset_iff, hx, hy]
  exact (card_pair hne).symm.trans_le (card_le_card hsub)

theorem leafCount_eq_two_iff_degree_le_two (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    leafCount G = 2 ↔ ∀ v, G.degree v ≤ 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hp (v : V) := ht.connected.preconnected.degree_pos_of_nontrivial v
  have hl (v : V) (_ : v ∈ univ) : 2 ≤ G.degree v + if G.degree v = 1 then 1 else 0 := by
    have := hp v
    split <;> omega
  have he : leafCount G = 2 ↔
      ∑ _ : V, 2 = ∑ v, (G.degree v + if G.degree v = 1 then 1 else 0) := by
    rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, G.sum_degrees_eq_twice_card_edges,
      ← sum_filter, sum_const, smul_eq_mul, mul_one, leafCount]
    have := ht.card_edgeFinset
    omega
  rw [he, sum_eq_sum_iff_of_le hl]
  constructor
  · intro h v
    have hv := h v (mem_univ _)
    split at hv <;> omega
  · intro h v _
    have hu := h v
    have hv := hp v
    split <;> omega

private theorem exists_iso_of_copy_degree_eq {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hc : G.Connected) (c : Copy H G)
    (hd : ∀ i, H.degree i = G.degree (c i)) : Nonempty (H ≃g G) := by
  have hmap (i : W) : Function.Surjective (c.mapNeighborSet i) := by
    apply (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨(c.mapNeighborSet i).injective, ?_⟩).2
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hd]
  have hin : Function.Surjective c := by
    have along {x y : V} (p : G.Walk x y) : (∃ i, c i = x) → ∃ i, c i = y := by
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hmap i ⟨y, hxy⟩
        exact ih ⟨j.val, congrArg Subtype.val hj⟩
    intro y
    obtain ⟨i⟩ := ‹Nonempty W›
    obtain ⟨p⟩ := hc (c i) y
    exact along p ⟨i, rfl⟩
  refine ⟨⟨Equiv.ofBijective c ⟨c.injective, hin⟩, ?_⟩⟩
  intro i j
  change G.Adj (c i) (c j) ↔ H.Adj i j
  refine ⟨fun h => ?_, c.toHom.map_adj⟩
  obtain ⟨k, hk⟩ := hmap i ⟨c j, h⟩
  have hkj : k.val = j := c.injective (congrArg Subtype.val hk)
  exact hkj ▸ k.property

private theorem two_le_degree_pathGraph {n : ℕ} (i : Fin (n + 1))
    (h0 : i.val ≠ 0) (hn : i.val ≠ n) : 2 ≤ (pathGraph (n + 1)).degree i := by
  rw [← card_neighborSet_eq_degree]
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  let a : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have ha : (pathGraph (n+1)).Adj i a := pathGraph_adj.mpr (Or.inr (by dsimp [a]; omega))
  have hb : (pathGraph (n+1)).Adj i b := pathGraph_adj.mpr (Or.inl rfl)
  refine ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩⟩
  intro he
  have he' : a = b := congrArg Subtype.val he
  have he'' : i.val - 1 = i.val + 1 := congrArg Fin.val he'
  omega

private theorem degree_pathGraph_le_two {n : ℕ} (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  let side (j : (pathGraph n).neighborSet i) : Bool := if j.val.val < i.val then true else false
  have hi : Function.Injective side := by
    intro a b he
    have ha := pathGraph_adj.mp a.property
    have hb := pathGraph_adj.mp b.property
    apply Subtype.ext
    apply Fin.ext
    unfold side at he
    split_ifs at he <;> omega
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_le_of_injective side hi).trans_eq Fintype.card_bool

theorem path_iso_of_isTree_of_leafCount_le_two (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hl : leafCount G ≤ 2) : Nonempty (pathGraph (Fintype.card V) ≃g G) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd := (leafCount_eq_two_iff_degree_le_two ht hn).mp
    (le_antisymm hl (two_le_leafCount_of_isTree ht hn))
  obtain ⟨x, y, hne, hx, hy⟩ := ht.exists_ne_and_degree_eq_one
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath x y
  let c := hp.pathGraphCopy
  have hc (i : Fin (p.length + 1)) : c i = p.getVert i.val := by
    exact p.support_getElem_eq_getVert (by rw [p.length_support]; exact i.isLt)
  have he (i : Fin (p.length + 1)) : (pathGraph (p.length + 1)).degree i = G.degree (c i) := by
    have : Nontrivial (Fin (p.length + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_fin]
      by_contra! hzero
      have hv := p.getVert_length
      rw [show p.length = 0 by omega, p.getVert_zero] at hv
      exact hne hv)
    have hlower := (connected_pathGraph_add_one p.length).preconnected.degree_pos_of_nontrivial i
    refine le_antisymm (c.degree_le i) ?_
    by_cases h0 : i.val = 0
    · rw [hc, h0, p.getVert_zero, hx]
      exact hlower
    by_cases hlast : i.val = p.length
    · rw [hc, hlast, p.getVert_length, hy]
      exact hlower
    exact (hd _).trans (two_le_degree_pathGraph i h0 hlast)
  obtain ⟨e⟩ := exists_iso_of_copy_degree_eq ht.connected c he
  have hn' : p.length + 1 = Fintype.card V :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr e.toEquiv)
  rw [← hn']
  exact ⟨e⟩

theorem isTree_leafCount_degree_of_path (hn : 3 ≤ Fintype.card V)
    (e : pathGraph (Fintype.card V) ≃g G) :
    G.IsTree ∧ leafCount G = 2 ∧ ∀ v, G.degree v ≤ 2 := by
  have ht := e.isTree_iff.mp (isTree_pathGraph.mpr (by omega))
  have hd (v : V) : G.degree v ≤ 2 :=
    (e.symm.toCopy.degree_le v).trans (degree_pathGraph_le_two _)
  exact ⟨ht, (leafCount_eq_two_iff_degree_le_two ht hn).mpr hd, hd⟩

end PositiveSquareEnergy
