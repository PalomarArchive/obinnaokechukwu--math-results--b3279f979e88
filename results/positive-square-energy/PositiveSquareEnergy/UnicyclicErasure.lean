module

public import PositiveSquareEnergy.UniqueCycle

@[expose] public section

/-!
# Erasure in unicyclic graphs

An injective homomorphism preserves a simple cycle as an unordered edge
set of the same length. After erasing an arbitrary vertex, any surviving
cycle belongs to one connected unicyclic part with a forest outside it.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}

/-- An injective homomorphism carries a cycle to its image on unordered pairs. -/
theorem IsCycleEdgeSet.map {E : Set (Sym2 W)} (hE : IsCycleEdgeSet K E)
    (f : K →g G) (hf : Function.Injective f) : IsCycleEdgeSet G (Sym2.map f '' E) := by
  obtain ⟨x, p, hp, rfl⟩ := hE
  exact ⟨f x, p.map f, hp.map hf, Walk.edgeSet_map _ _⟩

theorem unique_cycle_of_injective_hom (hu : ∃! E, IsCycleEdgeSet G E)
    (f : K →g G) (hf : Function.Injective f) (ha : ¬K.IsAcyclic) :
    ∃! E, IsCycleEdgeSet K E := by
  obtain ⟨x, p, hp⟩ : ∃ x, ∃ p : K.Walk x x, p.IsCycle := by
    by_contra! hn
    exact ha hn
  have hE : IsCycleEdgeSet K p.edgeSet := ⟨x, p, hp, rfl⟩
  exact ⟨_, hE, fun _ hF => Set.image_injective.mpr (Sym2.map.injective hf)
    (hu.unique (hF.map f hf) (hE.map f hf))⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Any surviving simple cycle has the original edge set and length after embedding. -/
theorem cycle_map_of_unicyclic (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    (f : K →g G) (hf : Function.Injective f) {x : W} {p : K.Walk x x} (hp : p.IsCycle) :
    (p.map f).IsCycle ∧ (p.map f).length = p.length ∧
      ∀ {y : V} (q : G.Walk y y), q.IsCycle →
        (p.map f).edgeSet = q.edgeSet ∧ p.length = q.length := by
  have hcycle : (p.map f).IsCycle := hp.map hf
  refine ⟨hcycle, Walk.length_map _ _, fun q hq =>
    ⟨cycle_edgeSet_eq_of_unicyclic hc hm hcycle hq, ?_⟩⟩
  exact (Walk.length_map f p).symm.trans (cycle_length_eq_of_unicyclic hc hm hcycle hq)

/-- Connectedness and uniqueness of the undirected simple cycle give m=n. -/
theorem card_edges_eq_of_unique_cycle (hc : G.Connected) (hu : ∃! E, IsCycleEdgeSet G E) :
    G.edgeFinset.card = Fintype.card V := by
  classical
  obtain ⟨E, hE⟩ := hu.exists
  obtain ⟨x, p, hp, rfl⟩ := hE
  let e := s(x, p.snd)
  have he : e ∈ p.edgeSet := Walk.mk_start_snd_mem_edges hp.not_nil
  have hb : ¬G.IsBridge e := fun hb => hb.notMem_edges_of_isCycle hp he
  have ht : (G.deleteEdges {e}).IsTree := by
    refine ⟨hc.preconnected.connected_deleteEdges_of_not_isBridge hb, ?_⟩
    intro y q hq
    have hC : IsCycleEdgeSet G q.edgeSet :=
      ⟨y, q.mapLe (G.deleteEdges_le {e}), hq.mapLe _, Walk.edgeSet_mapLe_eq_edgeSet _ _⟩
    have heq := hu.unique (show IsCycleEdgeSet G p.edgeSet from ⟨x, p, hp, rfl⟩) hC
    have hem : e ∈ q.edgeSet := heq ▸ he
    have hed := q.edges_subset_edgeSet hem
    rw [edgeSet_deleteEdges] at hed
    exact hed.2 rfl
  have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hset : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext a
    simp [edgeSet_deleteEdges, and_comm]
  rw [← ht.card_edgeFinset, hset, card_erase_add_one heG]

variable [DecidableEq V]

/-- A connected unicyclic induced component and an acyclic complement. -/
structure HasUnicyclicPart (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop where
  connected : (G.induce (U : Set V)).Connected
  card_edges : (G.induce (U : Set V)).edgeFinset.card = U.card
  acyclic : (G.induce (↑(univ \ U) : Set V)).IsAcyclic
  separated : ∀ i ∈ U, ∀ j ∉ U, ¬G.Adj i j

theorem exists_unicyclicPart_of_unique_cycle (hu : ∃! E, IsCycleEdgeSet G E) :
    ∃ U, HasUnicyclicPart G U := by
  classical
  obtain ⟨E, hE⟩ := hu.exists
  obtain ⟨x, p, hp, rfl⟩ := hE
  let C := G.connectedComponentMk x
  let U := C.supp.toFinset
  have he : (U : Set V) = C.supp := Set.coe_toFinset _
  have hsub (y : V) (hy : y ∈ p.support) : y ∈ (U : Set V) := by
    rw [he, ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound (p.takeUntil y hy).reachable).symm
  have hc : (G.induce (U : Set V)).Connected := by
    rw [he]
    exact C.maximal_connected_induce_supp.1
  have hn : ¬(G.induce (U : Set V)).IsAcyclic := by
    intro ha
    apply ha (p.induce _ hsub)
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce (U : Set V)).toHom)
    rwa [Walk.map_induce]
  have hu' := unique_cycle_of_injective_hom hu (SimpleGraph.Embedding.induce (U : Set V)).toHom
    Subtype.val_injective hn
  refine ⟨U, hc, (card_edges_eq_of_unique_cycle hc hu').trans (Fintype.card_coe U), ?_, ?_⟩
  · intro y q hq
    let f := (SimpleGraph.Embedding.induce (G := G) (↑(univ \ U) : Set V)).toHom
    have hq' : (q.map f).IsCycle := hq.map Subtype.val_injective
    have hE : IsCycleEdgeSet G p.edgeSet := ⟨x, p, hp, rfl⟩
    have heq : (q.map f).edgeSet = p.edgeSet := hu.unique ⟨_, _, hq', rfl⟩ hE
    have hmem : s(f y, (q.map f).snd) ∈ p.edgeSet := by
      rw [← heq]
      exact Walk.mk_start_snd_mem_edges hq'.not_nil
    exact (mem_sdiff.mp y.prop).2 (hsub _ (p.fst_mem_support_of_mem_edges hmem))
  · intro i hi j hj hij
    exact hj (Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hi) hij))

/-- Deleting any vertex leaves a forest or a single unicyclic component plus a forest. -/
theorem unicyclic_erasure (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V) (v : V) :
    let H := G.induce (↑(univ.erase v) : Set V)
    H.IsAcyclic ∨ ∃ U, HasUnicyclicPart H U := by
  intro H
  by_cases ha : H.IsAcyclic
  · exact Or.inl ha
  exact Or.inr (exists_unicyclicPart_of_unique_cycle
    (unique_cycle_of_injective_hom (existsUnique_cycleEdgeSet_of_unicyclic hc hm)
      (SimpleGraph.Embedding.induce (↑(univ.erase v) : Set V)).toHom Subtype.val_injective ha))

end PositiveSquareEnergy
