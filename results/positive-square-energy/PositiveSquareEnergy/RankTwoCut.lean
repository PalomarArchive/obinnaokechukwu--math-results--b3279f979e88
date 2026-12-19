module

public import PositiveSquareEnergy.GluingBounds
public import PositiveSquareEnergy.CutSelection
public import PositiveSquareEnergy.CycleComparison

@[expose] public section

/-!
# The rank-two branch of the no-cut argument

The selected side has no leaves. At rank two its cycles must cover the
whole side, so the interior is a tree. The cycle gluing inequality and
the unicyclic lower bound on the exterior then contradict minimality.
-/

namespace PositiveSquareEnergy.SmallCutSide

open Finset SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {U : Finset V}

theorem no_leaf (h : SmallCutSide G u U) (hm : MinimalCounterexample G)
    (v : (↑(insert u U) : Set V)) : (G.induce (↑(insert u U) : Set V)).degree v ≠ 1 := by
  let S := insert u U
  let B := G.induce (S : Set V)
  have large (x : (S : Set V)) (hx : x.val ∈ U) : 2 ≤ B.degree x :=
    (hm.two_le_degree x.val).trans_eq (h.toCutSide.degree_insert_eq hx).symm
  intro hv
  rcases mem_insert.mp v.property with hu | hu
  · obtain ⟨x, hvx, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    have hxu : x.val ≠ u := fun e => hvx.ne (Subtype.ext (hu.trans e.symm))
    have hx : x.val ∈ U := (mem_insert.mp x.property).resolve_left hxu
    have hne : (U.erase x.val).Nonempty := by
      have hd := large x hx
      have hl := B.degree_lt_card_verts x
      have hn : Fintype.card (S : Set V) = U.card + 1 :=
        (Fintype.card_coe _).trans (card_insert_of_notMem h.notMem)
      apply card_pos.mp
      rw [card_erase_of_mem hx]
      omega
    have hs : CutSide G x.val (U.erase x.val) := by
      refine ⟨notMem_erase _ _, ?_⟩
      intro y hy z hyz
      obtain ⟨hyx, hyU⟩ := mem_erase.mp hy
      rcases h.closed y hyU z hyz with hz | hz
      · by_cases hzx : z = x.val
        · exact Or.inr hzx
        · exact Or.inl (mem_erase.mpr ⟨hzx, hz⟩)
      · have hadj : B.Adj v ⟨y, mem_insert_of_mem hyU⟩ := by
          change G.Adj v.val y
          rw [hu, ← hz]
          exact hyz.symm
        exact (hyx (congrArg Subtype.val (huniq _ hadj))).elim
    have ho : (univ \ insert x.val (U.erase x.val)).Nonempty := by
      exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_insert.mp he).elim
        hxu.symm (fun hu' => h.notMem (mem_erase.mp hu').2)⟩⟩
    exact hs.not_connected_erase hne ho (h.deletions _ hx)
  · exact (show 1 < B.degree v from large v hu).ne' hv

theorem cycle_of_unicyclic (h : SmallCutSide G u U) (hm : MinimalCounterexample G)
    (hr : inducedRank G (insert u U) = 1) :
    (G.induce (U : Set V)).IsTree ∧
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (cycleGraph ℓ ≃g G.induce (↑(insert u U) : Set V)) := by
  let S := insert u U
  let B := G.induce (S : Set V)
  have hc : B.Connected := h.toCutSide.connected_insert hm.connected
  have he : B.edgeFinset.card = Fintype.card (S : Set V) := by
    have hn : Fintype.card (S : Set V) = S.card := Fintype.card_coe _
    change B.edgeFinset.card + 1 - S.card = 1 at hr
    omega
  have hn : ∀ x, B.degree x ≠ 1 := h.no_leaf hm
  constructor
  · refine ⟨h.connected, ?_⟩
    intro x p hp
    obtain ⟨c⟩ : cycleGraph p.length ⊑ G.induce (U : Set V) :=
      (cycleGraph_isContained_iff hp.three_le_length).mpr ⟨x, p, hp, rfl⟩
    let d : Copy (cycleGraph p.length) B :=
      ⟨⟨fun i => ⟨(c i).val, mem_insert_of_mem (c i).property⟩,
        fun hadj => c.toHom.map_adj hadj⟩,
        fun _ _ heq => c.injective (Subtype.ext (congrArg (fun z : (S : Set V) => z.val) heq))⟩
    obtain ⟨e, heq⟩ := exists_cycle_iso_of_no_leaf hc he hn hp.three_le_length d
    obtain ⟨i, hi⟩ := e.surjective ⟨u, mem_insert_self _ _⟩
    rw [heq] at hi
    have hval : (c i).val = u := congrArg Subtype.val hi
    exact h.notMem (hval ▸ (c i).property)
  · have hcy : ¬ B.IsAcyclic := by
      intro ha
      have ht : B.IsTree := ⟨hc, ha⟩
      have := ht.card_edgeFinset
      omega
    unfold SimpleGraph.IsAcyclic at hcy
    push Not at hcy
    obtain ⟨x, p, hp⟩ := hcy
    obtain ⟨c⟩ : cycleGraph p.length ⊑ B :=
      (cycleGraph_isContained_iff hp.three_le_length).mpr ⟨x, p, hp, rfl⟩
    obtain ⟨e, _⟩ := exists_cycle_iso_of_no_leaf hc he hn hp.three_le_length c
    exact ⟨_, hp.three_le_length, ⟨e⟩⟩

theorem not_rank_two (h : SmallCutSide G u U) (hm : MinimalCounterexample G)
    (hg : CycleGluing.{u}) (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) : False := by
  have hs := h.toCutSide.rank_add hm.connected
  have hb := h.toCutSide.rank_insert_pos hm h.nonempty
  have hh := h.toCutSide.rank_exterior_pos hm h.opposite_nonempty
  obtain ⟨ht, ℓ, hl, ⟨e⟩⟩ := h.cycle_of_unicyclic hm (by omega)
  have hr : inducedRank G (univ \ U) = 1 := by omega
  have hglue := hg V G u U h.toCutSide ht.isBipartite ℓ hl e
  have hext := h.toCutSide.connected_exterior hm.connected
  have he : (G.induce (↑(univ \ U) : Set V)).edgeFinset.card =
      Fintype.card (↑(univ \ U) : Set V) := by
    have hn : Fintype.card (↑(univ \ U) : Set V) = (univ \ U).card := Fintype.card_coe _
    unfold inducedRank at hr
    omega
  have hlower := (unicyclicBounds _ _ hext he).1
  have hlen : ℓ = (insert u U).card :=
    (Fintype.card_fin ℓ).symm.trans ((Fintype.card_congr e.toEquiv).trans (Fintype.card_coe _))
  have hn : Fintype.card (↑(univ \ U) : Set V) = (univ \ U).card := Fintype.card_coe _
  have hsum : (ℓ : ℝ) + Fintype.card (↑(univ \ U) : Set V) = (Fintype.card V : ℝ) + 1 := by
    rw [hlen, hn]
    exact_mod_cast h.toCutSide.card_insert_add_exterior
  linarith only [hglue, hlower, hm.upper, hsum, pentagonDeficit_lt_nineteen_div_eighty]

end PositiveSquareEnergy.SmallCutSide
