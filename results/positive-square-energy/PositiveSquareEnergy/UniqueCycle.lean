module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.RankOne

@[expose] public section

/-!
# The unique undirected cycle at rank one

Simple closed walks are counted by their sets of unordered edges, so
rotating or reversing a traversal does not change the cycle. Removing
any cycle edge of a connected unicyclic graph leaves a tree.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*}

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isTree_delete_cycle_edge_of_unicyclic (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} {p : G.Walk x x} (hp : p.IsCycle)
    {e : Sym2 V} (he : e ∈ p.edgeSet) : (G.deleteEdges {e}).IsTree := by
  classical
  have hb : ¬ G.IsBridge e := fun h => h.notMem_edges_of_isCycle hp he
  refine isTree_iff_connected_and_card.mpr
    ⟨hc.preconnected.connected_deleteEdges_of_not_isBridge hb, ?_⟩
  have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hset : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext a
    simp [edgeSet_deleteEdges, and_comm]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hset,
    card_erase_add_one heG, hm]

theorem cycle_edgeSet_eq_of_unicyclic (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    {x y : V} {p : G.Walk x x} {q : G.Walk y y} (hp : p.IsCycle) (hq : q.IsCycle) :
    p.edgeSet = q.edgeSet := by
  have hsub {a b : V} {r : G.Walk a a} {s : G.Walk b b} (hr : r.IsCycle) (hs : s.IsCycle) :
      r.edgeSet ⊆ s.edgeSet := by
    intro e he
    have ht := isTree_delete_cycle_edge_of_unicyclic hc hm hr he
    by_contra h
    have havoid : ∀ f, f ∈ s.edges → f ∉ ({e} : Set (Sym2 V)) := by
      intro f hf heq
      have hfe : f = e := heq
      exact h (hfe ▸ hf)
    exact ht.isAcyclic _ (hs.toDeleteEdges G {e} havoid)
  exact Set.Subset.antisymm (hsub hp hq) (hsub hq hp)

theorem cycle_length_eq_of_unicyclic (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    {x y : V} {p : G.Walk x x} {q : G.Walk y y} (hp : p.IsCycle) (hq : q.IsCycle) :
    p.length = q.length := by
  classical
  have hset := cycle_edgeSet_eq_of_unicyclic hc hm hp hq
  have hf : p.edges.toFinset = q.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset, ← Walk.mem_edgeSet, hset]
  rw [← p.length_edges, ← q.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    ← List.toFinset_card_of_nodup hq.isTrail.edges_nodup, hf]

theorem existsUnique_cycleEdgeSet_of_unicyclic (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) : ∃! E, IsCycleEdgeSet G E := by
  obtain ⟨x, p, hp⟩ := exists_cycle_of_unicyclic hc hm
  refine ⟨p.edgeSet, ⟨x, p, hp, rfl⟩, ?_⟩
  rintro E ⟨y, q, hq, rfl⟩
  exact cycle_edgeSet_eq_of_unicyclic hc hm hq hp

end PositiveSquareEnergy
