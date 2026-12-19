module

public import PositiveSquareEnergy.PentagonGraphs

@[expose] public section

/-!
# The three cores in the figure

The third core has three internally disjoint paths of length three.
It witnesses the proper inclusion in the graph class of cycle rank two.
Cycles are classified by their sets of unordered edges.
-/

namespace PositiveSquareEnergy

open SimpleGraph

theorem pentagon_core :
    (cycleGraph 5).Connected ∧ (cycleGraph 5).edgeFinset.card = Fintype.card (Fin 5) ∧
    (∀ v, (cycleGraph 5).degree v = 2) ∧ (∃! E, IsCycleEdgeSet (cycleGraph 5) E) := by
  have hc : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hd : ∀ v, (cycleGraph 5).degree v = 2 := fun _ => cycleGraph_degree_three_le (n := 2)
  have hm : (cycleGraph 5).edgeFinset.card = Fintype.card (Fin 5) := by
    have h := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    simp [hd] at h
    rw [Fintype.card_fin]
    omega
  exact ⟨hc, hm, hd, existsUnique_cycleEdgeSet_of_unicyclic hc hm⟩

theorem jStar_core :
    jStar.Connected ∧ jStar.edgeFinset.card = Fintype.card (Fin 5 ⊕ Fin 5) + 1 ∧
    ExactlyTwoCycles jStar ∧ jStar.IsBridge s(.inl 0, .inr 0) ∧
    ∀ v, jStar.degree v = if v = .inl 0 ∨ v = .inr 0 then 3 else 2 := by
  refine ⟨jStar_connected, ?_, jStar_exactlyTwoCycles, jStar_bridge, ?_⟩
  · rw [jStar_card_edges, jStar_card_vertices]
  · rintro (i | i)
    · by_cases hi : i = 0 <;> simp [jStar_degree_left, hi]
    · by_cases hi : i = 0 <;> simp [jStar_degree_right, hi]

/-- Endpoints are on the left. The six other labels record path and side. -/
abbrev ThetaVertex := Fin 2 ⊕ (Fin 3 × Fin 2)

/-- The rightmost graph in `fig:cores`, with one interior pair for each path. -/
def thetaCore : SimpleGraph ThetaVertex where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr (_, j) | .inr (_, j), .inl i => i = j
    | .inr (k, i), .inr (l, j) => k = l ∧ i ≠ j
  symm.symm
    | .inr (_, _), .inr (_, _) => fun h => ⟨h.1.symm, h.2.symm⟩
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr (_, _) => fun h => h.2 rfl

instance thetaCoreDecidableAdj : DecidableRel thetaCore.Adj := by
  rintro (i | ⟨k, i⟩) (j | ⟨l, j⟩) <;> simp [thetaCore] <;> infer_instance

/-- Each row of the picture gives a path between the two marked vertices. -/
def thetaPath (k : Fin 3) : thetaCore.Walk (.inl 0) (.inl 1) :=
  .cons (show thetaCore.Adj (.inl 0) (.inr (k, 0)) from rfl)
    (.cons (show thetaCore.Adj (.inr (k, 0)) (.inr (k, 1)) from ⟨rfl, by decide⟩)
      (.cons (show thetaCore.Adj (.inr (k, 1)) (.inl 1) from rfl) .nil))

theorem thetaPath_simple (k : Fin 3) :
    (thetaPath k).IsPath ∧ (thetaPath k).length = 3 := by
  rw [Walk.isPath_def]
  simp [thetaPath]

theorem thetaPath_disjoint {k l : Fin 3} (hkl : k ≠ l) :
    Disjoint (thetaPath k).edgeSet (thetaPath l).edgeSet ∧
    ∀ x ∈ (thetaPath k).support, x ∈ (thetaPath l).support → x = .inl 0 ∨ x = .inl 1 := by
  have hs : ∀ x ∈ (thetaPath k).support, x ∈ (thetaPath l).support → x = .inl 0 ∨ x = .inl 1 := by
    intro x hx hy
    simp [thetaPath] at hx hy
    grind
  refine ⟨Set.disjoint_left.mpr ?_, hs⟩
  rintro ⟨x, y⟩ hx hy
  have hxy : thetaCore.Adj x y := (thetaPath k).edges_subset_edgeSet hx
  have hh := hs x ((thetaPath k).fst_mem_support_of_mem_edges hx)
    ((thetaPath l).fst_mem_support_of_mem_edges hy)
  have hh' := hs y ((thetaPath k).snd_mem_support_of_mem_edges hx)
    ((thetaPath l).snd_mem_support_of_mem_edges hy)
  rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> exact hxy

theorem thetaPath_covers :
    (∀ x, ∃ i, x ∈ (thetaPath i).support) ∧
    (∀ e ∈ thetaCore.edgeSet, ∃ i, e ∈ (thetaPath i).edgeSet) := by
  constructor
  · rintro (i | ⟨k, i⟩)
    · refine ⟨0, ?_⟩
      fin_cases i <;> simp [thetaPath]
    · refine ⟨k, ?_⟩
      fin_cases i <;> simp [thetaPath]
  · rintro ⟨x, y⟩ he
    change thetaCore.Adj x y at he
    rcases x with i | ⟨k, i⟩ <;> rcases y with j | ⟨l, j⟩
    · exact he.elim
    · change i = j at he
      subst j
      refine ⟨l, ?_⟩
      fin_cases i <;> simp [thetaPath]
    · change j = i at he
      subst j
      refine ⟨k, ?_⟩
      fin_cases i <;> simp [thetaPath]
    · obtain ⟨rfl, hij⟩ := (show k = l ∧ i ≠ j from he)
      refine ⟨k, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [thetaPath]

theorem thetaCore_degree :
    (∀ i, thetaCore.degree (.inl i) = 3) ∧
    (∀ k i, thetaCore.degree (.inr (k, i)) = 2) := by
  constructor
  · intro i
    have h := thetaCore.degree_eq_sum_if_adj (R := ℕ) (.inl i)
    rw [Nat.cast_id, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
    rw [h]
    fin_cases i <;> norm_num [Fin.sum_univ_two, Fin.sum_univ_three, thetaCore]
  · intro k i
    have h := thetaCore.degree_eq_sum_if_adj (R := ℕ) (.inr (k, i))
    rw [Nat.cast_id, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
    rw [h]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> decide

theorem thetaCore_connected : thetaCore.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl 0, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := thetaPath_covers.1 x
  exact ⟨(thetaPath i).takeUntil x hi⟩

theorem thetaCore_size :
    Fintype.card ThetaVertex = 8 ∧ thetaCore.edgeFinset.card = 9 ∧
    thetaCore.edgeFinset.card = Fintype.card ThetaVertex + 1 := by
  have h := thetaCore.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  have hn : Fintype.card ThetaVertex = 8 := by simp [ThetaVertex]
  simp [thetaCore_degree.1, thetaCore_degree.2] at h
  omega

private theorem cycle_of_two_paths {V : Type*} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath) (hd : Disjoint p.edgeSet q.edgeSet)
    (hi : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v) :
    IsCycleEdgeSet G (p.edgeSet ∪ q.edgeSet) := by
  refine ⟨u, p.append q.reverse, ?_, by rw [Walk.edgeSet_append, Walk.edgeSet_reverse]⟩
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.reverse_isTrail_iff, Walk.tail_support_append,
    List.nodup_append']
  refine ⟨⟨hp.isTrail, hq.isTrail, ?_⟩, ?_, hp.support_nodup.tail,
    ?_, ?_⟩
  · refine List.disjoint_left.mpr fun e he he' => Set.disjoint_left.mp hd he ?_
    rw [← Walk.edgeSet_reverse q]
    exact he'
  · intro hn
    have he : s(u, p.snd) ∈ (p.append q.reverse).edgeSet := by
      rw [Walk.edgeSet_append]
      exact Or.inl (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne huv))
    rw [hn] at he
    simp at he
  · exact hq.reverse.support_nodup.tail
  · rw [List.disjoint_left]
    intro x hx hy
    have hxr : x ∈ q.support := by simpa using List.tail_subset _ hy
    rcases hi x (List.tail_subset _ hx) hxr with rfl | rfl
    · have h := hp.support_nodup
      rw [← p.cons_tail_support] at h
      exact (List.nodup_cons.mp h).1 hx
    · have h := hq.reverse.support_nodup
      rw [← q.reverse.cons_tail_support] at h
      exact (List.nodup_cons.mp h).1 hy

/-- Each pair of internally disjoint paths with disjoint edges gives a different cycle. -/
theorem three_cycles_of_paths {V : Type*} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (p : Fin 3 → G.Walk u v) (hp : ∀ i, (p i).IsPath)
    (hd : ∀ i j, i ≠ j → Disjoint (p i).edgeSet (p j).edgeSet)
    (hi : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v) :
    let C := fun i j => (p i).edgeSet ∪ (p j).edgeSet
    IsCycleEdgeSet G (C 0 1) ∧ IsCycleEdgeSet G (C 0 2) ∧ IsCycleEdgeSet G (C 1 2) ∧
      C 0 1 ≠ C 0 2 ∧ C 0 1 ≠ C 1 2 ∧ C 0 2 ≠ C 1 2 := by
  have cyc (i j : Fin 3) (h : i ≠ j) : IsCycleEdgeSet G ((p i).edgeSet ∪ (p j).edgeSet) :=
    cycle_of_two_paths huv (hp i) (hp j) (hd i j h) (hi i j h)
  have first (i : Fin 3) : s(u, (p i).snd) ∈ (p i).edgeSet :=
    Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne huv)
  have omitEdge (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      s(u, (p i).snd) ∉ (p j).edgeSet ∪ (p k).edgeSet := by
    rintro (h | h)
    · exact Set.disjoint_left.mp (hd i j hij) (first i) h
    · exact Set.disjoint_left.mp (hd i k hik) (first i) h
  refine ⟨cyc 0 1 (by decide), cyc 0 2 (by decide), cyc 1 2 (by decide), ?_, ?_, ?_⟩
  · intro he
    dsimp only at he
    apply omitEdge 1 0 2 (by decide) (by decide)
    rw [← he]
    exact Or.inr (first 1)
  · intro he
    dsimp only at he
    apply omitEdge 0 1 2 (by decide) (by decide)
    rw [← he]
    exact Or.inl (first 0)
  · intro he
    dsimp only at he
    apply omitEdge 0 1 2 (by decide) (by decide)
    rw [← he]
    exact Or.inl (first 0)

private def initialEdge (i : Fin 3) : Sym2 ThetaVertex := s(.inl 0, .inr (i, 0))

private theorem initialEdge_mem (i : Fin 3) : initialEdge i ∈ (thetaPath i).edgeSet :=
  List.Mem.head _

private theorem omitted_initial_edge {E : Set (Sym2 ThetaVertex)} (hE : IsCycleEdgeSet thetaCore E) :
    ∃ i, initialEdge i ∉ E := by
  obtain ⟨x, p, hp, rfl⟩ := hE
  by_contra! hall
  have hs : (Sum.inl 0 : ThetaVertex) ∈ p.support := p.fst_mem_support_of_mem_edges (hall 0)
  have hn := hp.ncard_neighborSet_toSubgraph_eq_two hs
  let f : Fin 3 → ThetaVertex := fun i => .inr (i, 0)
  have hf : Function.Injective f := by
    intro i j hij
    exact congrArg Prod.fst (Sum.inr.inj hij)
  have hsub : Set.range f ⊆ p.toSubgraph.neighborSet (.inl 0) := by
    rintro _ ⟨i, rfl⟩
    rw [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    exact hall i
  have hle := Set.ncard_le_ncard hsub p.finite_neighborSet_toSubgraph
  rw [Set.ncard_range_of_injective hf, hn] at hle
  simp at hle

private theorem eq_cycle_of_omitted_initial {E F : Set (Sym2 ThetaVertex)}
    (hE : IsCycleEdgeSet thetaCore E) (hF : IsCycleEdgeSet thetaCore F)
    {i : Fin 3} (he : initialEdge i ∉ E) (hf : initialEdge i ∉ F) : E = F := by
  have hc : (thetaCore.deleteEdges {initialEdge i}).Connected := by
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    obtain ⟨x, p, hp, hset⟩ := cycle_of_two_paths (by decide) (thetaPath_simple i).1
      (thetaPath_simple (i + 1)).1 (thetaPath_disjoint hne).1 (thetaPath_disjoint hne).2
    apply thetaCore_connected.preconnected.connected_deleteEdges_of_not_isBridge
    intro hb
    apply hb.notMem_edges_of_isCycle hp
    change initialEdge i ∈ p.edgeSet
    rw [hset]
    exact Or.inl (initialEdge_mem i)
  have hm : (thetaCore.deleteEdges {initialEdge i}).edgeFinset.card = Fintype.card ThetaVertex := by
    have hs : (thetaCore.deleteEdges {initialEdge i}).edgeFinset =
        thetaCore.edgeFinset.erase (initialEdge i) := by
      ext e
      simp [edgeSet_deleteEdges, and_comm]
    have hi := mem_edgeFinset.mpr ((thetaPath i).edges_subset_edgeSet (initialEdge_mem i))
    rw [hs, Finset.card_erase_of_mem hi, thetaCore_size.2.2, Nat.add_sub_cancel]
  have carry {C} (hC : IsCycleEdgeSet thetaCore C) (hmiss : initialEdge i ∉ C) :
      IsCycleEdgeSet (thetaCore.deleteEdges {initialEdge i}) C := by
    obtain ⟨x, p, hp, rfl⟩ := hC
    have ha : ∀ e ∈ p.edges, e ∉ ({initialEdge i} : Set (Sym2 ThetaVertex)) := by
      rintro e he' (rfl : e = initialEdge i)
      exact hmiss he'
    refine ⟨x, _, hp.toDeleteEdges thetaCore _ ha, ?_⟩
    rw [← Walk.edgeSet_mapLe_eq_edgeSet (thetaCore.deleteEdges_le _), Walk.mapLe_toDeleteEdges_eq]
  exact (existsUnique_cycleEdgeSet_of_unicyclic hc hm).unique (carry hE he) (carry hF hf)

/-- The three unordered edge unions exhaust all simple cycles of the pictured graph. -/
theorem thetaCore_cycles :
    let C := fun i j => (thetaPath i).edgeSet ∪ (thetaPath j).edgeSet
    C 0 1 ≠ C 0 2 ∧ C 0 1 ≠ C 1 2 ∧ C 0 2 ≠ C 1 2 ∧
      ∀ E, IsCycleEdgeSet thetaCore E ↔ E = C 0 1 ∨ E = C 0 2 ∨ E = C 1 2 := by
  obtain ⟨h01, h02, h12, hne, hne', hne''⟩ := three_cycles_of_paths (by decide) thetaPath
    (fun k => (thetaPath_simple k).1) (fun _ _ h => (thetaPath_disjoint h).1)
    (fun _ _ h => (thetaPath_disjoint h).2)
  refine ⟨hne, hne', hne'', fun E => ⟨?_, ?_⟩⟩
  · intro hE
    obtain ⟨i, hi⟩ := omitted_initial_edge hE
    have hmiss (j k : Fin 3) (hj : i ≠ j) (hk : i ≠ k) :
        initialEdge i ∉ (thetaPath j).edgeSet ∪ (thetaPath k).edgeSet := by
      rintro (h | h)
      · exact Set.disjoint_left.mp (thetaPath_disjoint hj).1 (initialEdge_mem i) h
      · exact Set.disjoint_left.mp (thetaPath_disjoint hk).1 (initialEdge_mem i) h
    fin_cases i
    · exact .inr (.inr (eq_cycle_of_omitted_initial hE h12 hi (hmiss 1 2 (by decide) (by decide))))
    · exact .inr (.inl (eq_cycle_of_omitted_initial hE h02 hi (hmiss 0 2 (by decide) (by decide))))
    · exact .inl (eq_cycle_of_omitted_initial hE h01 hi (hmiss 0 1 (by decide) (by decide)))
  · rintro (rfl | rfl | rfl)
    · exact h01
    · exact h02
    · exact h12

theorem thetaCore_not_exactlyTwoCycles : ¬ExactlyTwoCycles thetaCore := by
  intro h
  obtain ⟨hne, hne', hne'', hc⟩ := thetaCore_cycles
  have h01 := (hc _).mpr (Or.inl rfl)
  have h02 := (hc _).mpr (Or.inr (Or.inl rfl))
  have h12 := (hc _).mpr (Or.inr (Or.inr rfl))
  rcases h.classify h01 h02 hne h12 with h | h
  · exact hne' h.symm
  · exact hne'' h.symm

open scoped Classical in
/-- The inclusion is strict already on the eight labels of the third core. -/
theorem twoCycle_graphs_ssubset_rankTwo :
    {G : SimpleGraph ThetaVertex | G.Connected ∧ ExactlyTwoCycles G} ⊂
      {G : SimpleGraph ThetaVertex | G.Connected ∧
        G.edgeFinset.card = Fintype.card ThetaVertex + 1} := by
  have hs : {G : SimpleGraph ThetaVertex | G.Connected ∧ ExactlyTwoCycles G} ⊆
      {G : SimpleGraph ThetaVertex | G.Connected ∧
        G.edgeFinset.card = Fintype.card ThetaVertex + 1} :=
    fun _ h => ⟨h.1, h.2.card_edges h.1⟩
  refine (Set.ssubset_iff_of_subset hs).mpr ⟨thetaCore, ⟨thetaCore_connected, ?_⟩,
    fun h => thetaCore_not_exactlyTwoCycles h.2⟩
  have hi : (fun a b => Classical.propDecidable (thetaCore.Adj a b)) = thetaCoreDecidableAdj :=
    Subsingleton.elim _ _
  rw [hi]
  exact thetaCore_size.2.2

end PositiveSquareEnergy
