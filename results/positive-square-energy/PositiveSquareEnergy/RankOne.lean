module

public import PositiveSquareEnergy.CycleComparison

@[expose] public section

/-!
# The ordinary rows at cycle ranks zero and one

A connected graph with equal order and size contains a simple cycle.
The parity and sign calculations here apply to every such cycle. In the
even case the coloring of the reduced realization pulls back to all
vertices of the original graph.
-/

namespace PositiveSquareEnergy

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphPositiveEnergy_of_rank_zero (hc : G.Connected)
    (hr : G.edgeFinset.card + 1 - Fintype.card V = 0) :
    G.IsTree ∧ graphPositiveEnergy G = (Fintype.card V : ℝ) - 1 := by
  have hl := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hl
  have ht : G.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    omega
  exact ⟨ht, graphPositiveEnergy_of_isTree ht⟩

omit [DecidableEq V] in
theorem exists_cycle_of_unicyclic (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle := by
  by_contra! ha
  have ht : G.IsTree := ⟨hc, ha⟩
  have he := ht.card_edgeFinset
  omega

theorem isBipartite_of_unicyclic_even (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (he : Even p.length) : G.IsBipartite := by
  let R := Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)
  obtain ⟨W, fw, dw, H, da, iso, S, _, e, _, _, hmatrix, _, _, _, _⟩ :=
    R.exists_cycle_reduction hc hm p hp
  have hb : H.IsBipartite :=
    Colorable.of_hom iso.symm.toHom (IsBipartite.cycleGraph_of_even he)
  obtain ⟨c, hcol⟩ := S.exists_coloring_of_isBipartite hb
  refine ⟨⟨fun v => c (e.symm (R.root v)), ?_⟩⟩
  intro i j hij
  apply hcol
  rw [hmatrix, Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
  exact ((R.support i j).mp hij).2

theorem graphPositiveEnergy_of_unicyclic (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    (p.length % 4 = 1 → (Fintype.card V : ℝ) - pentagonDeficit ≤ graphPositiveEnergy G ∧
      graphPositiveEnergy G < (Fintype.card V : ℝ)) ∧
    (Even p.length → graphPositiveEnergy G = (Fintype.card V : ℝ)) ∧
    (p.length % 4 = 3 → graphPositiveEnergy G > (Fintype.card V : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmod
    have ho : Odd p.length := Nat.odd_iff.mpr (by omega)
    have he : Even ((p.length - 1) / 2) := Nat.even_iff.mpr (by omega)
    have hs := graphPositiveEnergy_sign_of_unicyclic_odd hc hm p hp ho
    rw [he.neg_one_pow] at hs
    refine ⟨(unicyclicBounds _ G hc hm).1.trans (attachmentInf_le_graphPositiveEnergy G), ?_⟩
    unfold Real.sign at hs
    split_ifs at hs <;> linarith
  · intro he
    exact graphPositiveEnergy_eq_card_of_isBipartite (isBipartite_of_unicyclic_even hc hm p hp he) hm
  · intro hmod
    have ho : Odd p.length := Nat.odd_iff.mpr (by omega)
    have he : Odd ((p.length - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hs := graphPositiveEnergy_sign_of_unicyclic_odd hc hm p hp ho
    rw [he.neg_one_pow] at hs
    unfold Real.sign at hs
    split_ifs at hs <;> linarith

end PositiveSquareEnergy
