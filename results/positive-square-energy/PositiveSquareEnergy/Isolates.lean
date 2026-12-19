module

public import PositiveSquareEnergy.Randic
public import Mathlib.Combinatorics.SimpleGraph.Sum

@[expose] public section

/-!
# Adjoining isolated vertices

Before `prop:trianglefree`, the two graph invariants are unchanged by isolates.
An induced embedding covering every endpoint of every edge handles both
restriction to a set containing the support and addition of an edgeless summand.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem graphPositiveEnergy_eq_sum_roots [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphPositiveEnergy G =
      ((G.adjMatrix ℂ).charpoly.roots.map fun z => if 0 < z.re then z.re ^ 2 else 0).sum := by
  rw [(G.isHermitian_adjMatrix ℂ).roots_charpoly_eq_eigenvalues, Multiset.map_map,
    graphPositiveEnergy, positiveEnergy, Finset.sum_eq_multiset_sum]
  rfl

section Embedding

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) (hs : H.support ⊆ Set.range f)

include hs

private theorem graphPositiveEnergy_eq_of_embedding [DecidableEq V] [DecidableEq W] :
    graphPositiveEnergy G = graphPositiveEnergy H := by
  let T := (Set.range f)ᶜ
  let e : V ⊕ T ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl T)).trans
      (Equiv.Set.sumCompl (Set.range f))
  have hzero (x : T) (y : W) : ¬ H.Adj x.val y :=
    fun h => x.prop (hs h.mem_support_left)
  have hblock : reindex e.symm e.symm (H.adjMatrix ℂ) =
      fromBlocks (G.adjMatrix ℂ) 0 0 (0 : Matrix T T ℂ) := by
    ext (i | i) (j | j)
    · change H.adjMatrix ℂ (f i) (f j) = G.adjMatrix ℂ i j
      simp only [adjMatrix_apply, f.map_adj_iff]
    · change H.adjMatrix ℂ (f i) j.val = 0
      simp [adjMatrix_apply, mt Adj.symm (hzero j (f i))]
    · change H.adjMatrix ℂ i.val (f j) = 0
      simp [adjMatrix_apply, hzero i]
    · change H.adjMatrix ℂ i.val j.val = 0
      simp [adjMatrix_apply, hzero i]
  have hp : (H.adjMatrix ℂ).charpoly =
      (G.adjMatrix ℂ).charpoly * Polynomial.X ^ Fintype.card T := by
    rw [← charpoly_reindex e.symm (H.adjMatrix ℂ), hblock,
      charpoly_fromBlocks_zero₁₂, charpoly_zero]
  have hn := (H.adjMatrix ℂ).charpoly_monic.ne_zero
  rw [hp] at hn
  rw [graphPositiveEnergy_eq_sum_roots, graphPositiveEnergy_eq_sum_roots, hp,
    Polynomial.roots_mul hn, Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add,
    Multiset.nsmul_singleton, Multiset.map_replicate, Multiset.sum_replicate]
  simp

private theorem randicIndex_eq_of_embedding :
    randicIndex G = randicIndex H := by
  have hd (v : V) : H.degree (f v) = G.degree v :=
    SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := f)
      ((H.neighborSet_subset_support (f v)).trans hs)
  unfold randicIndex
  refine Finset.sum_bij (fun a _ => Sym2.map f a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨u, v⟩ := a
    exact mem_edgeFinset.mpr (f.map_adj_iff.mpr (mem_edgeFinset.mp ha))
  · exact fun _ _ _ _ h => Sym2.map.injective f.injective h
  · intro b hb
    obtain ⟨x, y⟩ := b
    have h : H.Adj x y := mem_edgeFinset.mp hb
    obtain ⟨u, rfl⟩ := hs h.mem_support_left
    obtain ⟨v, rfl⟩ := hs h.mem_support_right
    exact ⟨s(u, v), mem_edgeFinset.mpr (f.map_adj_iff.mp h), rfl⟩
  · intro a _
    obtain ⟨u, v⟩ := a
    rw [Sym2.map_mk, edgeDegreeRoot_mk, edgeDegreeRoot_mk, hd, hd]

end Embedding

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Removing any set of isolated vertices preserves the positive square energy. -/
theorem graphPositiveEnergy_induce_of_support_subset [DecidableEq V] {S : Set V} [Fintype S]
    (hs : G.support ⊆ S) :
    graphPositiveEnergy (G.induce S) = graphPositiveEnergy G := by
  apply graphPositiveEnergy_eq_of_embedding (SimpleGraph.Embedding.induce S)
  exact fun x hx => ⟨⟨x, hs hx⟩, rfl⟩

/-- Removing any set of isolated vertices preserves the Randić index. -/
theorem randicIndex_induce_of_support_subset {S : Set V} [Fintype S] (hs : G.support ⊆ S) :
    randicIndex (G.induce S) = randicIndex G := by
  apply randicIndex_eq_of_embedding (SimpleGraph.Embedding.induce S)
  exact fun x hx => ⟨⟨x, hs hx⟩, rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem support_sum_bot_subset (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).support ⊆ Set.range (Sum.inl : V → V ⊕ W) := by
  rintro (v | w) h
  · exact ⟨v, rfl⟩
  · obtain ⟨(x | x), hx⟩ := h <;> simp at hx

/-- Adjoining an arbitrary finite set of isolates preserves the positive square energy. -/
theorem graphPositiveEnergy_sum_bot [DecidableEq V] (W : Type*) [Fintype W] [DecidableEq W] :
    graphPositiveEnergy (G ⊕g (⊥ : SimpleGraph W)) = graphPositiveEnergy G := by
  exact (graphPositiveEnergy_eq_of_embedding SimpleGraph.Embedding.sumInl
    (support_sum_bot_subset G W)).symm

/-- Adjoining an arbitrary finite set of isolates preserves the Randić index. -/
theorem randicIndex_sum_bot (W : Type*) [Fintype W] :
    randicIndex (G ⊕g (⊥ : SimpleGraph W)) = randicIndex G := by
  exact (randicIndex_eq_of_embedding SimpleGraph.Embedding.sumInl
    (support_sum_bot_subset G W)).symm

end PositiveSquareEnergy
