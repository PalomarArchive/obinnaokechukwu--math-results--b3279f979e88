module

public import PositiveSquareEnergy.RankTwoDegrees
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Long odd cycles through a cubic vertex

When deleting u leaves a tree, a cycle is determined up to its orientation
by the two neighbors of u that it visits. Opposite colors in the tree give
at most two such pairs for an odd cycle through a cubic vertex.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A simple cycle visits as many distinct vertices as its length. -/
theorem card_cycle_support {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have hs : p.support.toFinset = p.tail.support.toFinset := by
    rw [← Walk.cons_support_tail hp.not_nil, List.toFinset_cons]
    exact insert_eq_of_mem (List.mem_toFinset.mpr p.tail.end_mem_support)
  rw [hs, List.toFinset_card_of_nodup hp.isPath_tail.support_nodup, Walk.length_support,
    Walk.length_tail_add_one hp.not_nil]

variable [Fintype V]

/-- Removing u from a cycle leaves a path between two of its neighbors in the tree. -/
theorem exists_path_of_cycle_of_tree_deletion (u : V)
    (ht : (G.induce (↑(univ.erase u) : Set V)).IsTree) {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) :
    ∃ (a b : (↑(univ.erase u) : Set V)) (q : (G.induce (↑(univ.erase u) : Set V)).Walk a b),
      G.Adj u a.val ∧ G.Adj u b.val ∧ q.IsPath ∧ q.length + 2 = p.length ∧
        p.support.toFinset = insert u (q.support.toFinset.image Subtype.val) := by
  let s : Set V := ↑(univ.erase u)
  have hu : u ∈ p.support := by
    by_contra h
    have he (z : V) (hz : z ∈ p.support) : z ∈ s :=
      mem_erase.mpr ⟨fun e => h (e ▸ hz), mem_univ _⟩
    apply ht.isAcyclic (p.induce s he)
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    rw [Walk.map_induce]
    exact hp
  let r := p.rotate u hu
  have hr : r.IsCycle := hp.rotate hu
  have htail : ¬r.tail.Nil := by
    intro h
    have hz := h.length_eq_zero
    have hl := hr.three_le_length
    rw [Walk.length_tail] at hz
    omega
  have hsub (z : V) (hz : z ∈ r.tail.dropLast.support) : z ∈ s := by
    have hn := hr.isPath_tail.support_nodup
    rw [← Walk.support_dropLast_concat htail] at hn
    exact mem_erase.mpr ⟨(List.nodup_append.mp hn).2.2 z hz u (by simp), mem_univ _⟩
  let q := r.tail.dropLast.induce s hsub
  have hm : q.map (SimpleGraph.Embedding.induce s).toHom = r.tail.dropLast :=
    Walk.map_induce _ _
  refine ⟨_, _, q, Walk.adj_snd hr.not_nil, (Walk.adj_penultimate htail).symm, ?_, ?_, ?_⟩
  · apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    rw [hm]
    exact hr.isPath_tail.dropLast
  · have he := congrArg Walk.length hm
    rw [Walk.length_map] at he
    change q.length = r.tail.dropLast.length at he
    have h₁ := Walk.length_dropLast_add_one htail
    have h₂ := Walk.length_tail_add_one hr.not_nil
    have h₃ : r.length = p.length := Walk.length_rotate _ _ _
    omega
  · have hs : q.support.toFinset.image Subtype.val = r.tail.dropLast.support.toFinset := by
      have he := congrArg Walk.support hm
      rw [Walk.support_map] at he
      change q.support.map Subtype.val = r.tail.dropLast.support at he
      rw [← he]
      ext z
      simp only [mem_image, List.mem_toFinset, List.mem_map]
    rw [hs]
    ext z
    rw [List.mem_toFinset, ← p.mem_support_rotate_iff u hu]
    change z ∈ r.support ↔ _
    rw [← Walk.cons_support_tail hr.not_nil, ← Walk.support_dropLast_concat htail]
    simp only [List.mem_cons, List.mem_append, mem_insert, List.mem_toFinset]
    tauto

variable [DecidableRel G.Adj]

private theorem card_opposite_pairs {α : Type*} (N : Finset α) (hN : N.card ≤ 3)
    (c : α → Bool) :
    (N.filter fun x => c x = true).card * (N.filter fun x => ¬c x = true).card ≤ 2 := by
  have hs := card_filter_add_card_filter_not (s := N) (fun x => c x = true)
  let a := (N.filter fun x => c x = true).card
  let b := (N.filter fun x => ¬c x = true).card
  have hab : a + b ≤ 3 := hs.trans_le hN
  change a * b ≤ 2
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with ha | ha | ha | ha <;>
    rw [ha] <;> omega

/-- A family of at most two large supports covers every long odd cycle. -/
theorem exists_long_odd_support_cover (u : V) (hd : G.degree u = 3)
    (ht : (G.induce (↑(univ.erase u) : Set V)).IsTree) :
    ∃ C : Finset (Finset V), C.card ≤ 2 ∧ (∀ s ∈ C, 5 ≤ s.card) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 5 ≤ p.length →
        p.support.toFinset ∈ C := by
  let s : Set V := ↑(univ.erase u)
  let T := G.induce s
  obtain ⟨c₀⟩ := ht.isBipartite
  let c : T.Coloring Bool := recolorOfEquiv T finTwoEquiv c₀
  let N := univ.filter fun v : s => G.Adj u v.val
  let A := N.filter fun v => c v = true
  let B := N.filter fun v => ¬c v = true
  have hN : N.card ≤ 3 := by
    have hsub : N.image Subtype.val ⊆ G.neighborFinset u := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact (G.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
    have h := card_le_card hsub
    rwa [card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, hd] at h
  choose path hpath using fun a b : s => (ht.existsUnique_path a b).exists
  let f : s × s → Finset V := fun e => insert u ((path e.1 e.2).support.toFinset.image Subtype.val)
  refine ⟨((A ×ˢ B).image f).filter fun t => 5 ≤ t.card, ?_, ?_, ?_⟩
  · apply (card_filter_le _ _).trans
    apply card_image_le.trans
    rw [card_product]
    exact card_opposite_pairs N hN c
  · exact fun t ht => (mem_filter.mp ht).2
  · intro x p hp ho hl
    refine mem_filter.mpr ⟨?_, (card_cycle_support p hp).symm ▸ hl⟩
    obtain ⟨a, b, q, ha, hb, hq, he, hs⟩ := exists_path_of_cycle_of_tree_deletion u ht p hp
    have hodd : Odd q.length := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k - 1, by omega⟩
    have hcol := (c.odd_length_iff_not_congr q).mp hodd
    have haN : a ∈ N := mem_filter.mpr ⟨mem_univ _, ha⟩
    have hbN : b ∈ N := mem_filter.mpr ⟨mem_univ _, hb⟩
    by_cases hca : c a = true
    · have hcb : ¬c b = true := fun h => hcol.mpr h hca
      refine mem_image.mpr ⟨(a, b), mem_product.mpr
        ⟨mem_filter.mpr ⟨haN, hca⟩, mem_filter.mpr ⟨hbN, hcb⟩⟩, ?_⟩
      have hq' := (ht.existsUnique_path a b).unique (hpath a b) hq
      change insert u ((path a b).support.toFinset.image Subtype.val) = _
      rw [hq', hs]
    · have hcb := hcol.mp hca
      refine mem_image.mpr ⟨(b, a), mem_product.mpr
        ⟨mem_filter.mpr ⟨hbN, hcb⟩, mem_filter.mpr ⟨haN, hca⟩⟩, ?_⟩
      have hq' := (ht.existsUnique_path b a).unique (hpath b a) hq.reverse
      change insert u ((path b a).support.toFinset.image Subtype.val) = _
      rw [hq', hs, Walk.support_reverse]
      simp

/-- Each support of size at least five misses at most n−5 possible deleted vertices. -/
theorem card_longOddDeletions_le_twice (u : V) (hd : G.degree u = 3)
    (ht : (G.induce (↑(univ.erase u) : Set V)).IsTree) :
    (longOddDeletions G).card ≤ 2 * (Fintype.card V - 5) := by
  obtain ⟨C, hC, hs, hall⟩ := exists_long_odd_support_cover u hd ht
  have hsub : longOddDeletions G ⊆ C.biUnion (fun s => univ \ s) := by
    intro v hv
    obtain ⟨x, p, hp, ho, hl⟩ := ((mem_longOddDeletions G v).mp hv).2
    let e : G.induce (↑(univ.erase v) : Set V) ↪g G := SimpleGraph.Embedding.induce _
    have hm : (p.map e.toHom).IsCycle := hp.map e.injective
    have hin := hall (e x) (p.map e.toHom) hm (by simpa using ho) (by simpa using hl)
    refine mem_biUnion.mpr ⟨_, hin, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    rw [List.mem_toFinset, Walk.support_map, List.mem_map]
    rintro ⟨y, _, hy⟩
    exact (mem_erase.mp y.property).1 hy
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  calc
    ∑ s ∈ C, (univ \ s).card ≤ ∑ _s ∈ C, (Fintype.card V - 5) := by
      apply sum_le_sum
      intro s h
      rw [card_sdiff_of_subset (subset_univ s), card_univ]
      exact Nat.sub_le_sub_left (hs s h) _
    _ ≤ 2 * (Fintype.card V - 5) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hC

end PositiveSquareEnergy
