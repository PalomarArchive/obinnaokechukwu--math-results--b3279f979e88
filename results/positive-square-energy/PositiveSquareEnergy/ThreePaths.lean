module

public import PositiveSquareEnergy.RankTwoDegrees

@[expose] public section

/-!
# Three paths at cycle rank two

Each neighbor of the first cubic vertex gives a path through its deletion
tree to the second one. The opposite deletion tree separates the interiors.
The incident edges then exhaust each degree, proving full coverage.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u w : V}

private theorem paths_intersect_only_at_ends
    (htw : (G.induce (↑(univ.erase w) : Set V)).IsTree) {p q : G.Walk u w}
    (hp : p.IsPath) (hq : q.IsPath) (hne : p.snd ≠ q.snd)
    (x : V) (hx : x ∈ p.support) (hy : x ∈ q.support) : x = u ∨ x = w := by
  by_cases hu : x = u
  · exact Or.inl hu
  by_cases hw : x = w
  · exact Or.inr hw
  let S : Set V := ↑(univ.erase w)
  have hsub {r : G.Walk u w} (hr : r.IsPath) (hrx : x ∈ r.support) :
      ∀ z ∈ (r.takeUntil x hrx).support, z ∈ S := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => Walk.endpoint_notMem_support_takeUntil hr hrx (Ne.symm hw)
      (e ▸ hz), mem_univ _⟩
  let r := (p.takeUntil x hx).induce S (hsub hp hx)
  let t := (q.takeUntil x hy).induce S (hsub hq hy)
  let f := (SimpleGraph.Embedding.induce (G := G) S).toHom
  have hr : r.map f = p.takeUntil x hx := Walk.map_induce _ _
  have ht : t.map f = q.takeUntil x hy := Walk.map_induce _ _
  have er : r.IsPath := Walk.IsPath.of_map (f := f) (hr.symm ▸ hp.takeUntil hx)
  have et : t.IsPath := Walk.IsPath.of_map (f := f) (ht.symm ▸ hq.takeUntil hy)
  have he : p.takeUntil x hx = q.takeUntil x hy := by
    rw [← hr, ← ht, (htw.existsUnique_path _ _).unique er et]
  exact (hne (by rw [← Walk.snd_takeUntil hu p hx, ← Walk.snd_takeUntil hu q hy, he])).elim

omit [Fintype V] in
private theorem paths_share_no_edge {p q : G.Walk u w}
    (hp : p.IsPath) (hq : q.IsPath) (hne : p.snd ≠ q.snd)
    (hs : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = w) :
    Disjoint p.edges.toFinset q.edges.toFinset := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ hx hy
  have ep : s(x, y) ∈ p.edges := List.mem_toFinset.mp hx
  have eq : s(x, y) ∈ q.edges := List.mem_toFinset.mp hy
  have hleft := hs x (p.fst_mem_support_of_mem_edges ep) (q.fst_mem_support_of_mem_edges eq)
  have hright := hs y (p.snd_mem_support_of_mem_edges ep) (q.snd_mem_support_of_mem_edges eq)
  rcases hleft with rfl | hxw
  · exact hne ((hp.eq_snd_of_mem_edges ep).symm.trans (hq.eq_snd_of_mem_edges eq))
  have hyu := hright.resolve_right fun hyw => (p.adj_of_mem_edges ep).ne (hxw.trans hyw.symm)
  rw [hyu, Sym2.eq_swap] at ep eq
  exact hne ((hp.eq_snd_of_mem_edges ep).symm.trans (hq.eq_snd_of_mem_edges eq))

variable [DecidableRel G.Adj]

private theorem three_paths_from_neighbors (hne : u ≠ w) (hu : G.degree u = 3)
    (htu : (G.induce (↑(univ.erase u) : Set V)).IsTree) :
    ∃ P : Fin 3 → G.Walk u w, (∀ i, (P i).IsPath) ∧ Function.Injective (fun i => (P i).snd) := by
  let a := (Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree u).trans hu)).symm
  let S : Set V := ↑(univ.erase u)
  let f := (SimpleGraph.Embedding.induce (G := G) S).toHom
  have he (i : Fin 3) : ∃ p : G.Walk u w, p.IsPath ∧ p.snd = (a i).val := by
    have h : G.Adj u (a i).val := (a i).prop
    let x : S := ⟨(a i).val, mem_erase.mpr ⟨h.ne.symm, mem_univ _⟩⟩
    let y : S := ⟨w, mem_erase.mpr ⟨hne.symm, mem_univ _⟩⟩
    obtain ⟨p, hp⟩ := htu.connected.exists_isPath x y
    have hh : (p.map f).IsPath := Walk.IsPath.map (f := f) Subtype.val_injective hp
    refine ⟨Walk.cons h (p.map f), hh.cons ?_, Walk.snd_cons _ _⟩
    rw [Walk.support_map]
    rintro hm
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hm
    exact (mem_erase.mp z.prop).1 hz
  choose P hP hP' using he
  refine ⟨P, hP, ?_⟩
  intro i j hij
  exact a.injective (Subtype.ext ((hP' i).symm.trans (hij.trans (hP' j))))

private theorem edge_at_cubic_vertex (P : Fin 3 → G.Walk u w)
    (hd : ∀ i j, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset)
    {v y : V} (hv : G.degree v = 3) (hy : G.Adj v y)
    (f : Fin 3 → V) (hf : ∀ i, s(v, f i) ∈ (P i).edges) :
    ∃ i, s(v, y) ∈ (P i).edges := by
  let a : Fin 3 → G.neighborSet v := fun i => ⟨f i, (P i).adj_of_mem_edges (hf i)⟩
  have hs : Function.Surjective a := by
    apply (Fintype.bijective_iff_injective_and_card a |>.mpr ⟨?_, ?_⟩).2
    · intro i j hij
      have he : f i = f j := congrArg Subtype.val hij
      by_contra hne
      exact Finset.disjoint_left.mp (hd i j hne) (List.mem_toFinset.mpr (hf i))
        (List.mem_toFinset.mpr (by rw [he]; exact hf j))
    · rw [Fintype.card_fin, G.card_neighborSet_eq_degree, hv]
  obtain ⟨i, hi⟩ := hs ⟨y, hy⟩
  have he : f i = y := congrArg Subtype.val hi
  exact ⟨i, he ▸ hf i⟩

private theorem edge_at_internal_vertex {p : G.Walk u w} (hp : p.IsPath)
    {v y : V} (hx : v ∈ p.support) (hu : v ≠ u) (hw : v ≠ w) (hv : G.degree v = 2)
    (hy : G.Adj v y) : s(v, y) ∈ p.edges := by
  let r := p.takeUntil v hx
  let t := p.dropUntil v hx
  have er : s(v, r.penultimate) ∈ r.edges := by
    rw [Sym2.eq_swap]
    exact Walk.mk_penultimate_end_mem_edges (Walk.not_nil_of_ne hu.symm)
  have et : s(v, t.snd) ∈ t.edges := Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne hw)
  have hne : r.penultimate ≠ t.snd := by
    intro h
    exact List.disjoint_left.mp (hp.isTrail.disjoint_edges_takeUntil_dropUntil hx) er
      (by rw [h]; exact et)
  have he : G.neighborFinset v = {r.penultimate, t.snd} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(G.mem_neighborFinset v _).mpr (r.adj_of_mem_edges er),
        (G.mem_neighborFinset v _).mpr (t.adj_of_mem_edges et)⟩
    · rw [card_pair hne, G.card_neighborFinset_eq_degree, hv]
  have hm := (G.mem_neighborFinset v _).mpr hy
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact p.edges_takeUntil_subset_edges hx er
  · exact p.edges_dropUntil_subset_edges hx et

/-- The two tree deletions give three internally disjoint paths covering the entire graph. -/
theorem exists_three_paths_of_tree_deletions (u w : V) (hne : u ≠ w)
    (hu : G.degree u = 3) (hw : G.degree w = 3)
    (hr : ∀ v : V, v ≠ u → v ≠ w → G.degree v = 2)
    (htu : (G.induce (↑(univ.erase u) : Set V)).IsTree)
    (htw : (G.induce (↑(univ.erase w) : Set V)).IsTree) :
    ∃ P : Fin 3 → G.Walk u w, (∀ i, (P i).IsPath) ∧
      (∀ i j, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (P i).support, v ∈ (P j).support → v = u ∨ v = w) ∧
      (∀ v : V, ∃ i, v ∈ (P i).support) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ (P i).edges) := by
  obtain ⟨P, hP, hi⟩ := three_paths_from_neighbors hne hu htu
  have hs (i j : Fin 3) (hij : i ≠ j) :=
    paths_intersect_only_at_ends htw (hP i) (hP j) (hi.ne hij)
  have hd (i j : Fin 3) (hij : i ≠ j) :=
    paths_share_no_edge (hP i) (hP j) (hi.ne hij) (hs i j hij)
  have hcov (v y : V) (hv : ∃ i, v ∈ (P i).support) (hy : G.Adj v y) :
      ∃ i, s(v, y) ∈ (P i).edges := by
    by_cases hvu : v = u
    · subst v
      exact edge_at_cubic_vertex P hd hu hy (fun i => (P i).snd)
        (fun _ => Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne hne))
    by_cases hvw : v = w
    · subst v
      apply edge_at_cubic_vertex P hd hw hy (fun i => (P i).penultimate)
      intro i
      rw [Sym2.eq_swap]
      exact Walk.mk_penultimate_end_mem_edges (Walk.not_nil_of_ne hne)
    obtain ⟨i, he⟩ := hv
    exact ⟨i, edge_at_internal_vertex (hP i) he hvu hvw (hr v hvu hvw) hy⟩
  have hwalk {x y : V} (p : G.Walk x y) :
      (∃ i, x ∈ (P i).support) → ∃ i, y ∈ (P i).support := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro hx
      obtain ⟨i, he⟩ := hcov _ _ hx h
      exact ih ⟨i, (P i).snd_mem_support_of_mem_edges he⟩
  have hv (v : V) : ∃ i, v ∈ (P i).support := by
    by_cases he : v = u
    · exact ⟨0, he.symm ▸ (P 0).start_mem_support⟩
    let S : Set V := ↑(univ.erase u)
    let x : S := ⟨w, mem_erase.mpr ⟨hne.symm, mem_univ _⟩⟩
    let y : S := ⟨v, mem_erase.mpr ⟨he, mem_univ _⟩⟩
    obtain ⟨p⟩ := htu.connected x y
    exact hwalk (p.map (SimpleGraph.Embedding.induce S).toHom) ⟨0, (P 0).end_mem_support⟩
  refine ⟨P, hP, hd, hs, hv, ?_⟩
  rintro ⟨x, y⟩ he
  exact hcov x y (hv x) (mem_edgeFinset.mp he)

end PositiveSquareEnergy
