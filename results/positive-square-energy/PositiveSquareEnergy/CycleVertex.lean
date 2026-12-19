module

public import PositiveSquareEnergy.CycleSplitData
public import PositiveSquareEnergy.CycleSides
public import PositiveSquareEnergy.CutConnectivity

@[expose] public section

/-!
# Splitting two cycles through a common vertex

Break each cycle at its last edge to get a tree. Cutting the first
edge of the first cycle then separates the two open cycle paths.
-/

namespace PositiveSquareEnergy.ExactlyTwoCycles

open Finset SimpleGraph

section Cut

variable {V : Type*} {G : SimpleGraph V} {u : V} {p q : G.Walk u u}

private theorem first_ne_last (hp : p.IsCycle) : s(u, p.snd) ≠ s(u, p.penultimate) := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, h'⟩
  · exact hp.snd_ne_penultimate h
  · exact hp.snd_ne_penultimate (h'.trans h)

private theorem separated_neighbors [Fintype V] (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet) :
    ∃ U, CutSide G u U ∧ p.snd ∈ U ∧ q.snd ∉ U := by
  classical
  let e := s(u, p.penultimate)
  let f := s(u, q.penultimate)
  let g := s(u, p.snd)
  have he : e ∈ p.edgeSet := by
    change s(u, p.penultimate) ∈ p.edges
    rw [Sym2.eq_swap]
    exact Walk.mk_penultimate_end_mem_edges hp.not_nil
  have hf : f ∈ q.edgeSet := by
    change s(u, q.penultimate) ∈ q.edges
    rw [Sym2.eq_swap]
    exact Walk.mk_penultimate_end_mem_edges hq.not_nil
  have hE : IsCycleEdgeSet G p.edgeSet := ⟨u, p, hp, rfl⟩
  have hF : IsCycleEdgeSet G q.edgeSet := ⟨u, q, hq, rfl⟩
  have hd := Set.disjoint_left.mp (h.disjoint hc hE hF hne)
  let T := G.deleteEdges {e, f}
  have ht : T.IsTree := h.isTree_delete_cycle_edges hc hE hF hne he hf
  have hfirst := Walk.mk_start_snd_mem_edges hp.not_nil
  have hfirst' := Walk.mk_start_snd_mem_edges hq.not_nil
  have hpa : T.Adj u p.snd := by
    refine deleteEdges_adj.mpr ⟨Walk.adj_snd hp.not_nil, ?_⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun hm => hm.elim (first_ne_last hp) fun heq => hd hfirst (heq.symm ▸ hf)
  have hb : T.IsBridge g := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hpa
  let H := T.deleteEdges {g}
  have hqa : H.Adj u q.snd := by
    refine deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨Walk.adj_snd hq.not_nil, ?_⟩, ?_⟩
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact fun hm => hm.elim (fun heq => hd he (heq ▸ hfirst')) (first_ne_last hq)
    · rw [Set.mem_singleton_iff]
      exact fun heq => hd hfirst (show g ∈ q.edgeSet from heq ▸ hfirst')
  let U := univ.filter fun i => H.Reachable p.snd i
  have mem (v : V) : v ∈ U ↔ H.Reachable p.snd v := by simp [U]
  have hu : u ∉ U := fun hmem => SimpleGraph.isBridge_iff.mp hb ((mem u).mp hmem).symm
  have hcut : CutSide G u U := by
    refine ⟨hu, ?_⟩
    intro i hi j hij
    by_cases hj : j = u
    · exact Or.inr hj
    have hi' : i ≠ u := fun heq => hu (heq ▸ hi)
    have hdiff (w : V) : s(i, j) ≠ s(u, w) := by
      intro heq
      exact (Sym2.eq_iff.mp heq).elim (fun he => hi' he.1) (fun he => hj he.2)
    have hij' : H.Adj i j := by
      refine deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨hij, ?_⟩, hdiff p.snd⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact fun heq => heq.elim (hdiff p.penultimate) (hdiff q.penultimate)
    exact Or.inl ((mem j).mpr (((mem i).mp hi).trans hij'.reachable))
  exact ⟨U, hcut, (mem _).mpr Reachable.rfl, fun hmem =>
    hu ((mem u).mpr (((mem _).mp hmem).trans hqa.symm.reachable))⟩

private theorem support_on_side [DecidableEq V] (hp : p.IsCycle) {U : Finset V}
    (hcut : CutSide G u U) (hs : p.snd ∈ U) :
    ∀ v ∈ p.support, v ∈ insert u U := by
  have walk {a b : V} (r : G.Walk a b) : a ∈ U → u ∉ r.support → b ∈ U := by
    induction r with
    | nil => exact fun ha _ => ha
    | @cons a z b haz r ih =>
      intro ha hu
      have hu' : u ∉ r.support := fun hmem => hu (List.Mem.tail _ hmem)
      have hz : z ≠ u := fun heq => hu' (heq ▸ r.start_mem_support)
      exact ih ((hcut.closed _ ha _ haz).resolve_right hz) hu'
  intro v hv
  by_cases he : v = u
  · exact mem_insert.mpr (Or.inl he)
  have hv' : v ∈ p.tail.support := by
    rw [← Walk.cons_support_tail hp.not_nil] at hv
    exact (List.mem_cons.mp hv).resolve_left he
  exact mem_insert_of_mem (walk (p.tail.takeUntil v hv') hs
    (Walk.endpoint_notMem_support_takeUntil hp.isPath_tail hv' (Ne.symm he)))

end Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {p : G.Walk x x} {q : G.Walk y y}

/-- The shared-vertex case in `prop:two`, with a cut at the specified common vertex. -/
theorem vertex_split_of_common (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet)
    {u : V} (hu : u ∈ p.support) (hu' : u ∈ q.support) :
    ∃ U, CycleVertexSplit G u U ∧ (∀ v ∈ p.support, v ∈ insert u U) ∧
      (∀ v ∈ q.support, v ∈ univ \ U) := by
  let r := p.rotate u hu
  let t := q.rotate u hu'
  have hr : r.IsCycle := hp.rotate hu
  have ht : t.IsCycle := hq.rotate hu'
  have her : r.edgeSet = p.edgeSet := Set.ext fun _ => (p.rotate_edges u hu).perm.mem_iff
  have het : t.edgeSet = q.edgeSet := Set.ext fun _ => (q.rotate_edges u hu').perm.mem_iff
  obtain ⟨U, hcut, hs, hs'⟩ := h.separated_neighbors hc hr ht (by rwa [her, het])
  have hop : t.snd ∈ univ \ insert u U := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    exact fun he => (mem_insert.mp he).elim (Walk.adj_snd ht.not_nil).ne.symm hs'
  have hL (v : V) (hv : v ∈ p.support) : v ∈ insert u U :=
    support_on_side hr hcut hs v ((p.mem_support_rotate_iff u hu).mpr hv)
  have hR (v : V) (hv : v ∈ q.support) : v ∈ univ \ U := by
    rw [← hcut.insert_opposite]
    exact support_on_side ht hcut.opposite hop v ((q.mem_support_rotate_iff u hu').mpr hv)
  have hcL := hcut.connected_insert hc
  have hcR := hcut.connected_exterior hc
  have hmemr : r.snd ∈ p.support :=
    (p.mem_support_rotate_iff u hu).mp
      (r.snd_mem_support_of_mem_edges (Walk.mk_start_snd_mem_edges hr.not_nil))
  have hmemt : t.snd ∈ q.support :=
    (q.mem_support_rotate_iff u hu').mp
      (t.snd_mem_support_of_mem_edges (Walk.mk_start_snd_mem_edges ht.not_nil))
  have hcardL := h.card_induce_of_contains_cycle hp hq hne _ hcL hL
    ⟨t.snd, hmemt, (mem_sdiff.mp hop).2⟩
  have hcardR := h.card_induce_of_contains_cycle hq hp hne.symm _ hcR hR
    ⟨r.snd, hmemr, fun hmem => (mem_sdiff.mp hmem).2 hs⟩
  have hacyL := h.acyclic_induce_of_misses_cycles hp hq hne U
    ⟨u, hu, hcut.notMem⟩ ⟨u, hu', hcut.notMem⟩
  have hacyR := h.acyclic_induce_of_misses_cycles hp hq hne ((univ \ U).erase u)
    ⟨u, hu, notMem_erase _ _⟩ ⟨u, hu', notMem_erase _ _⟩
  exact ⟨U, ⟨hcut, hcL, hcR, hcardL, hcardR, hacyL, hacyR⟩, hL, hR⟩

end PositiveSquareEnergy.ExactlyTwoCycles
