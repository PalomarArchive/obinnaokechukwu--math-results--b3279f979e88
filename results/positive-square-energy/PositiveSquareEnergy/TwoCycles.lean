module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.UniqueCycle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

/-!
# Graphs with exactly two simple cycles

Count cycles by their unordered edge sets. Meeting both cycles with two
edge deletions gives a spanning tree. Uniqueness of paths in that tree
shows that the two cycles share at most one vertex.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*}

namespace ExactlyTwoCycles

variable {G : SimpleGraph V} {E F C : Set (Sym2 V)} {e f : Sym2 V}

/-- Any choice of two distinct witnesses exhausts all simple cycles. -/
theorem classify (h : ExactlyTwoCycles G) (hE : IsCycleEdgeSet G E)
    (hF : IsCycleEdgeSet G F) (hne : E ≠ F) (hC : IsCycleEdgeSet G C) :
    C = E ∨ C = F := by
  obtain ⟨A, B, _, hpair⟩ := h
  have := (hpair _).mp hE
  have := (hpair _).mp hF
  have := (hpair _).mp hC
  grind

/-- An edge is a bridge precisely when it lies outside both cycles. -/
theorem isBridge_iff (h : ExactlyTwoCycles G) (hE : IsCycleEdgeSet G E)
    (hF : IsCycleEdgeSet G F) (hne : E ≠ F) (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ e ∉ E ∧ e ∉ F := by
  constructor
  · intro hb
    obtain ⟨_, p, hp, rfl⟩ := hE
    obtain ⟨_, q, hq, rfl⟩ := hF
    exact ⟨hb.notMem_edges_of_isCycle hp, hb.notMem_edges_of_isCycle hq⟩
  rintro ⟨heE, heF⟩
  apply (isBridge_iff_forall_cycle_notMem he).mpr
  intro x p hp
  change e ∉ p.edgeSet
  rcases h.classify hE hF hne ⟨x, p, hp, rfl⟩ with hh | hh <;> rwa [hh]

private theorem acyclic_delete_of_hits (S : Set (Sym2 V))
    (hh : ∀ C, IsCycleEdgeSet G C → ∃ e ∈ C, e ∈ S) : (G.deleteEdges S).IsAcyclic := by
  intro x p hp
  have hC : IsCycleEdgeSet G p.edgeSet := by
    exact ⟨x, p.mapLe (G.deleteEdges_le S), hp.mapLe _, Walk.edgeSet_mapLe_eq_edgeSet _ _⟩
  obtain ⟨e, he, heS⟩ := hh _ hC
  have hkeep := p.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at hkeep
  exact hkeep.2 heS

private theorem cycle_survives_delete (hF : IsCycleEdgeSet G F) (he : e ∉ F) :
    IsCycleEdgeSet (G.deleteEdges {e}) F := by
  obtain ⟨x, p, hp, rfl⟩ := hF
  have hs : ∀ f ∈ p.edges, f ∉ ({e} : Set (Sym2 V)) := by
    intro f hf hfe
    have hfe' : f = e := hfe
    exact he (hfe' ▸ hf)
  refine ⟨x, _, hp.toDeleteEdges G {e} hs, ?_⟩
  rw [← Walk.edgeSet_mapLe_eq_edgeSet (G.deleteEdges_le {e}), Walk.mapLe_toDeleteEdges_eq]

private theorem connected_delete_cycle_edge (hc : G.Connected) (hE : IsCycleEdgeSet G E)
    (he : e ∈ E) : (G.deleteEdges {e}).Connected := by
  obtain ⟨_, p, hp, rfl⟩ := hE
  exact hc.preconnected.connected_deleteEdges_of_not_isBridge
    (fun hb => hb.notMem_edges_of_isCycle hp he)

private theorem cycle_arc {x a b : V} {p : G.Walk x x} (hp : p.IsCycle)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hne : a ≠ b) :
    ∃ r : G.Walk a b, r.IsPath ∧ r.edgeSet ⊆ p.edgeSet ∧ ∃ e ∈ p.edgeSet, e ∉ r.edgeSet := by
  classical
  let t := p.rotate a ha
  have ht : t.IsCycle := hp.rotate ha
  have hm : b ∈ t.support := (p.mem_support_rotate_iff _ ha).mpr hb
  have hsub : t.edgeSet ⊆ p.edgeSet := fun _ he => (p.rotate_edges a ha).perm.mem_iff.mp he
  refine ⟨t.takeUntil b hm, ht.isPath_takeUntil hm,
    fun _ he => hsub (t.edges_takeUntil_subset_edges hm he), ?_⟩
  have he := Walk.mk_start_snd_mem_edges (p := t.dropUntil b hm) (Walk.not_nil_of_ne hne.symm)
  refine ⟨_, hsub (t.edges_dropUntil_subset_edges hm he), ?_⟩
  exact fun h => List.disjoint_left.mp (ht.isTrail.disjoint_edges_takeUntil_dropUntil hm) h he

variable [Fintype V]

private theorem card_delete_edge [DecidableEq V] [DecidableRel G.Adj] (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have hset : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext a
    simp [edgeSet_deleteEdges, and_comm]
  rw [hset, card_erase_add_one (mem_edgeFinset.mpr he)]

/-- A shared edge would yield a tree on deletion and hence a unique cycle on restoration. -/
theorem disjoint (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hE : IsCycleEdgeSet G E) (hF : IsCycleEdgeSet G F) (hne : E ≠ F) :
    Disjoint E F := by
  classical
  rw [Set.disjoint_left]
  intro e he hf
  have ht : (G.deleteEdges {e}).IsTree := by
    refine ⟨connected_delete_cycle_edge hc hE he, acyclic_delete_of_hits _ ?_⟩
    intro C hC
    rcases h.classify hE hF hne hC with rfl | rfl <;> exact ⟨e, by assumption, rfl⟩
  obtain ⟨_, p, hp, rfl⟩ := hE
  obtain ⟨_, q, hq, rfl⟩ := hF
  have hm : G.edgeFinset.card = Fintype.card V :=
    (card_delete_edge (p.edges_subset_edgeSet he)).symm.trans ht.card_edgeFinset
  exact hne (cycle_edgeSet_eq_of_unicyclic hc hm hp hq)

/-- Every choice of one edge per cycle yields a spanning tree after deletion. -/
theorem isTree_delete_cycle_edges (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hE : IsCycleEdgeSet G E) (hF : IsCycleEdgeSet G F) (hne : E ≠ F)
    (he : e ∈ E) (hf : f ∈ F) : (G.deleteEdges {e, f}).IsTree := by
  have hF' := cycle_survives_delete hF (Set.disjoint_left.mp (h.disjoint hc hE hF hne) he)
  have hconn := connected_delete_cycle_edge (connected_delete_cycle_edge hc hE he) hF' hf
  rw [deleteEdges_deleteEdges, Set.singleton_union] at hconn
  refine ⟨hconn, acyclic_delete_of_hits _ ?_⟩
  intro C hC
  rcases h.classify hE hF hne hC with rfl | rfl
  · exact ⟨e, he, Set.mem_insert _ _⟩
  · exact ⟨f, hf, Set.mem_insert_of_mem _ rfl⟩

/-- Connected graphs with exactly two simple cycles have one more edge than vertices. -/
theorem card_edges [DecidableRel G.Adj] (h : ExactlyTwoCycles G) (hc : G.Connected) :
    G.edgeFinset.card = Fintype.card V + 1 := by
  classical
  obtain ⟨E, F, hne, hh⟩ := h
  have h : ExactlyTwoCycles G := ⟨E, F, hne, hh⟩
  have hE := (hh E).mpr (Or.inl rfl)
  have hF := (hh F).mpr (Or.inr rfl)
  obtain ⟨x, p, hp, rfl⟩ := hE
  obtain ⟨y, q, hq, rfl⟩ := hF
  have he := Walk.mk_start_snd_mem_edges hp.not_nil
  have hf := Walk.mk_start_snd_mem_edges hq.not_nil
  have ht := h.isTree_delete_cycle_edges hc ⟨x, p, hp, rfl⟩ ⟨y, q, hq, rfl⟩ hne he hf
  have hd := Set.disjoint_left.mp (h.disjoint hc ⟨x, p, hp, rfl⟩ ⟨y, q, hq, rfl⟩ hne) he
  have hs : s(y, q.snd) ∈ (G.deleteEdges {s(x, p.snd)}).edgeSet := by
    rw [edgeSet_deleteEdges]
    refine ⟨q.edges_subset_edgeSet hf, ?_⟩
    intro hmem
    have heq : s(y, q.snd) = s(x, p.snd) := hmem
    exact hd (heq ▸ hf)
  have hfirst := card_delete_edge (p.edges_subset_edgeSet he)
  have hsecond := card_delete_edge hs
  have ht' : ((G.deleteEdges {s(x, p.snd)}).deleteEdges {s(y, q.snd)}).IsTree := by
    rw [deleteEdges_deleteEdges, Set.singleton_union]
    exact ht
  rw [← hfirst, ← hsecond, ht'.card_edgeFinset]

/-- Any two distinct undirected cycles have at most one common vertex. -/
theorem support_inter_subsingleton (h : ExactlyTwoCycles G) (hc : G.Connected)
    {x y : V} {p : G.Walk x x} {q : G.Walk y y}
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet) :
    Set.Subsingleton ({v | v ∈ p.support} ∩ {v | v ∈ q.support}) := by
  rintro a ⟨hap, haq⟩ b ⟨hbp, hbq⟩
  by_contra hab
  obtain ⟨r, hr, hsub, e, he, her⟩ := cycle_arc hp hap hbp hab
  obtain ⟨t, ht, hsub', f, hf, hft⟩ := cycle_arc hq haq hbq hab
  have hE : IsCycleEdgeSet G p.edgeSet := ⟨x, p, hp, rfl⟩
  have hF : IsCycleEdgeSet G q.edgeSet := ⟨y, q, hq, rfl⟩
  have hd := Set.disjoint_left.mp (h.disjoint hc hE hF hne)
  have htree := h.isTree_delete_cycle_edges hc hE hF hne he hf
  have hr' : ∀ g ∈ r.edges, g ∉ ({e, f} : Set (Sym2 V)) := by
    intro g hg hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hgf
    · exact her hg
    · have heq : g = f := hgf
      exact hd (hsub hg) (heq.symm ▸ hf)
  have ht' : ∀ g ∈ t.edges, g ∉ ({e, f} : Set (Sym2 V)) := by
    intro g hg hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hgf
    · exact hd he (hsub' hg)
    · have heq : g = f := hgf
      exact hft (heq ▸ hg)
  have heq : r = t := by
    have heq' := (htree.existsUnique_path a b).unique (hr.toDeleteEdges G _ hr')
      (ht.toDeleteEdges G _ ht')
    rw [← Walk.mapLe_toDeleteEdges_eq _ (p := r) hr',
      ← Walk.mapLe_toDeleteEdges_eq _ (p := t) ht', heq']
  have hfirst := Walk.mk_start_snd_mem_edges (p := r) (Walk.not_nil_of_ne hab)
  exact hd (hsub hfirst) (hsub' (by rw [← heq]; exact hfirst))

end ExactlyTwoCycles

variable {G : SimpleGraph V} {E F : Set (Sym2 V)}

/-- One undirected simple cycle cannot be properly contained in another. -/
theorem IsCycleEdgeSet.eq_of_subset (hE : IsCycleEdgeSet G E)
    (hF : IsCycleEdgeSet G F) (hs : E ⊆ F) : E = F := by
  classical
  obtain ⟨x, p, hp, rfl⟩ := hE
  obtain ⟨y, q, hq, rfl⟩ := hF
  have sub : p.support ⊆ q.support := by
    intro a ha
    obtain ⟨e, he, ha'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp ha
    exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hq.not_nil).mpr ⟨e, hs he, ha'⟩
  have he {a b : V} (ha : a ∈ p.support) (hb : s(a, b) ∈ q.edges) :
      s(a, b) ∈ p.edges := by
    have hne : p.toSubgraph.neighborSet a = q.toSubgraph.neighborSet a := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ q.finite_neighborSet_toSubgraph
      · intro z hz
        rw [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges] at hz ⊢
        exact hs hz
      · rw [hp.ncard_neighborSet_toSubgraph_eq_two ha,
          hq.ncard_neighborSet_toSubgraph_eq_two (sub ha)]
    rw [← Walk.adj_toSubgraph_iff_mem_edges, ← Subgraph.mem_neighborSet, hne,
      Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    exact hb
  have hw {a b : V} (r : G.Walk a b) : r.edgeSet ⊆ q.edgeSet → a ∈ p.support →
      b ∈ p.support := by
    induction r with
    | nil => exact fun _ ha => ha
    | cons h r ih =>
      intro hr ha
      apply ih (fun _ hmem => hr (List.Mem.tail _ hmem))
      exact p.snd_mem_support_of_mem_edges (he ha (hr (List.Mem.head _)))
  have hback : q.support ⊆ p.support := by
    intro z hz
    have hx := sub p.start_mem_support
    have hz' := (q.mem_support_rotate_iff x hx).mpr hz
    apply hw ((q.rotate x hx).takeUntil z hz') _ p.start_mem_support
    exact fun _ hmem => (q.rotate_edges x hx).perm.mem_iff.mp
      ((q.rotate x hx).edges_takeUntil_subset_edges hz' hmem)
  refine Set.Subset.antisymm hs ?_
  rintro ⟨a, b⟩ hab
  exact he (hback (q.fst_mem_support_of_mem_edges hab)) hab

/-- At rank two, two edge-disjoint cycles exhaust all simple cycles. -/
theorem exactlyTwoCycles_of_disjoint [Fintype V] [DecidableRel G.Adj] (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hE : IsCycleEdgeSet G E) (hF : IsCycleEdgeSet G F) (hd : Disjoint E F) :
    ExactlyTwoCycles G := by
  classical
  have hne : E ≠ F := by
    rintro rfl
    obtain ⟨_, p, hp, rfl⟩ := hE
    have he := Walk.mk_start_snd_mem_edges hp.not_nil
    exact Set.disjoint_left.mp hd he he
  refine ⟨E, F, hne, fun C => ⟨?_, ?_⟩⟩
  · intro hC
    by_cases heq : C = F
    · exact Or.inr heq
    left
    symm
    apply hE.eq_of_subset hC
    intro e he
    by_contra heC
    have hF' := ExactlyTwoCycles.cycle_survives_delete hF (Set.disjoint_left.mp hd he)
    have hC' := ExactlyTwoCycles.cycle_survives_delete hC heC
    have hc' := ExactlyTwoCycles.connected_delete_cycle_edge hc hE he
    have hm' : (G.deleteEdges {e}).edgeFinset.card = Fintype.card V := by
      obtain ⟨_, p, _, rfl⟩ := hE
      exact Nat.add_right_cancel
        ((ExactlyTwoCycles.card_delete_edge (p.edges_subset_edgeSet he)).trans hm)
    exact heq ((existsUnique_cycleEdgeSet_of_unicyclic hc' hm').unique hC' hF')
  · rintro (rfl | rfl) <;> assumption

end PositiveSquareEnergy
