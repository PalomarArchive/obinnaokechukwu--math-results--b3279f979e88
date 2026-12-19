module

public import PositiveSquareEnergy.UnicyclicPhase
public import PositiveSquareEnergy.UnicyclicErasure

@[expose] public section

/-!
# Unicyclic phase bounds after erasing one vertex

A forest has phase zero. If a cycle remains, it belongs to one component
and its preserved length gives the same phase sign as before erasure.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphPhase_eq_unicyclicPart {U : Finset V} (h : HasUnicyclicPart G U)
    {t : ℝ} (ht : 0 < t) :
    graphPhase G t = graphPhase (G.induce (U : Set V)) t := by
  have hd : Disjoint U (univ \ U) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hs : ∀ i ∈ U, ∀ j ∈ univ \ U, ¬ G.Adj i j :=
    fun i hi j hj => h.separated i hi j (mem_sdiff.mp hj).2
  rw [graphPhase_of_partition G U _ hd (union_sdiff_of_subset (subset_univ _)) hs ht,
    graphPhase_eq_zero_of_isBipartite _ h.acyclic.isBipartite, add_zero]

theorem graphPhase_erase_comparison (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) (v : V) {t : ℝ} (ht : 0 < t) :
    let H := G.induce (↑(univ.erase v) : Set V)
    (H.IsAcyclic → graphPhase H t = 0) ∧
    (¬ H.IsAcyclic → Real.sign (graphPhase H t) = Real.sign (graphPhase G t)) ∧
    -(π / 2) < graphPhase H t ∧ graphPhase H t ≤ pentagonPhase t ∧
      pentagonPhase t < π / 2 := by
  intro H
  refine ⟨fun ha => graphPhase_eq_zero_of_isBipartite _ ha.isBipartite t, ?_⟩
  rcases unicyclic_erasure hc hm v with ha | ⟨U, h⟩
  · refine ⟨fun hn => (hn ha).elim, ?_⟩
    rw [graphPhase_eq_zero_of_isBipartite H ha.isBipartite]
    exact ⟨neg_lt_zero.mpr (by positivity), (pentagonPhase_pos ht).le, Real.arctan_lt_pi_div_two _⟩
  · have hcard := h.card_edges.trans (Fintype.card_coe U).symm
    rw [graphPhase_eq_unicyclicPart h ht]
    refine ⟨fun _ => ?_, graphPhase_one_sided h.connected hcard ht⟩
    obtain ⟨x, p, hp⟩ := exists_cycle_of_unicyclic h.connected hcard
    let f : H.induce (U : Set _) →g G := ⟨fun i => i.val.val, fun hij => hij⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
    obtain ⟨hmap, hlen, _⟩ := cycle_map_of_unicyclic hc hm f hf hp
    rw [graphPhase_sign_of_unicyclic h.connected hcard p hp ht,
      graphPhase_sign_of_unicyclic hc hm (p.map f) hmap ht, hlen]

theorem graphPhase_erase_same_weak_sign (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) (v : V) {t : ℝ} (ht : 0 < t) :
    let H := G.induce (↑(univ.erase v) : Set V)
    (0 ≤ graphPhase G t ∧ 0 ≤ graphPhase H t) ∨
      (graphPhase G t ≤ 0 ∧ graphPhase H t ≤ 0) := by
  intro H
  obtain ⟨hz, hs, _⟩ := graphPhase_erase_comparison hc hm v ht
  by_cases ha : H.IsAcyclic
  · rw [hz ha]
    exact (le_total 0 (graphPhase G t)).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨h, le_rfl⟩)
  have he : Real.sign (graphPhase H t) = Real.sign (graphPhase G t) := hs ha
  unfold Real.sign at he
  split_ifs at he <;> first | exact Or.inl ⟨by linarith, by linarith⟩ |
    exact Or.inr ⟨by linarith, by linarith⟩

theorem abs_graphPhase_sub_erase_lt_pi_div_two (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) (v : V) {t : ℝ} (ht : 0 < t) :
    |graphPhase G t - graphPhase (G.induce (↑(univ.erase v) : Set V)) t| < π / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := graphPhase_one_sided hc hm ht
  obtain ⟨_, _, h₄, h₅, _⟩ := graphPhase_erase_comparison hc hm v ht
  apply abs_lt.mpr
  rcases graphPhase_erase_same_weak_sign hc hm v ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    constructor <;> linarith

end PositiveSquareEnergy
