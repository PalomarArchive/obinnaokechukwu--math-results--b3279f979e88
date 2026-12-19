module

public import PositiveSquareEnergy.UnicyclicErasure
public import PositiveSquareEnergy.TwoCycles

@[expose] public section

/-!
# Induced sides of a graph with exactly two cycles

A missing vertex excludes a cycle from the side. Keeping one cycle and
excluding the other leaves exactly one cycle, so a connected such side
has as many edges as vertices.
-/

namespace PositiveSquareEnergy.ExactlyTwoCycles

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V} {p : G.Walk x x} {q : G.Walk y y}

private theorem not_image_of_missed_vertex (hp : p.IsCycle) {S : Finset V}
    (hmiss : ∃ v ∈ p.support, v ∉ S) {E : Set (Sym2 (S : Set V))}
    (hE : IsCycleEdgeSet (G.induce (S : Set V)) E) :
    Sym2.map Subtype.val '' E ≠ p.edgeSet := by
  obtain ⟨v, hv, hv'⟩ := hmiss
  obtain ⟨z, r, hr, rfl⟩ := hE
  let f := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
  intro he
  have hset : (r.map f).edgeSet = p.edgeSet := (Walk.edgeSet_map f r).trans he
  have hm : v ∈ (r.map f).support := by
    obtain ⟨e, hem, hev⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    have hm : e ∈ (r.map f).edgeSet := by rw [hset]; exact hem
    have hr' : (r.map f).IsCycle := hr.map Subtype.val_injective
    exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hr'.not_nil).mpr ⟨e, hm, hev⟩
  rw [Walk.support_map] at hm
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
  exact hv' (hw ▸ w.prop)

/-- The two omitted labels may coincide. -/
theorem acyclic_induce_of_misses_cycles (h : ExactlyTwoCycles G)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet) (S : Finset V)
    (hmiss : ∃ v ∈ p.support, v ∉ S) (hmiss' : ∃ v ∈ q.support, v ∉ S) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro z r hr
  have hE : IsCycleEdgeSet (G.induce (S : Set V)) r.edgeSet := ⟨z, r, hr, rfl⟩
  have him := hE.map (SimpleGraph.Embedding.induce (S : Set V)).toHom Subtype.val_injective
  exact (h.classify ⟨x, p, hp, rfl⟩ ⟨y, q, hq, rfl⟩ hne him).elim
    (not_image_of_missed_vertex hp hmiss hE) (not_image_of_missed_vertex hq hmiss' hE)

/-- A connected induced side containing precisely the first cycle is unicyclic. -/
theorem card_induce_of_contains_cycle [DecidableRel G.Adj] (h : ExactlyTwoCycles G)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet) (S : Finset V)
    (hc : (G.induce (S : Set V)).Connected)
    (hsub : ∀ v ∈ p.support, v ∈ S) (hmiss : ∃ v ∈ q.support, v ∉ S) :
    (G.induce (S : Set V)).edgeFinset.card = S.card := by
  let f := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
  have him {E : Set (Sym2 (S : Set V))} (hE : IsCycleEdgeSet (G.induce (S : Set V)) E) :
      Sym2.map f '' E = p.edgeSet := by
    have he := hE.map f Subtype.val_injective
    exact (h.classify ⟨x, p, hp, rfl⟩ ⟨y, q, hq, rfl⟩ hne he).resolve_right
      (not_image_of_missed_vertex hq hmiss hE)
  have hu : ∃! E, IsCycleEdgeSet (G.induce (S : Set V)) E := by
    let r := p.induce (S : Set V) hsub
    have hr : r.IsCycle := by
      apply Walk.IsCycle.of_map (f := f)
      exact (show r.map f = p from Walk.map_induce _ _).symm ▸ hp
    have hE : IsCycleEdgeSet (G.induce (S : Set V)) r.edgeSet := ⟨_, r, hr, rfl⟩
    refine ⟨_, hE, fun _ hF => ?_⟩
    have hi : Function.Injective f := Subtype.val_injective
    exact Set.image_injective.mpr (Sym2.map.injective hi) ((him hF).trans (him hE).symm)
  exact (card_edges_eq_of_unique_cycle hc hu).trans (Fintype.card_coe S)

end PositiveSquareEnergy.ExactlyTwoCycles
