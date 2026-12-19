module

public import GraphSpectrum.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! # The unordered pairs in Figure 1

Two copies retain only the neighbors with the same tag. In a blow-up
each neighbor contributes both tags. Apply the degree-sum identity to
the graphs and their complements to count edges and independent pairs.
-/

noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum

private theorem regular_counts (G : Graph) (n d : ℕ) (hn : Fintype.card G.V = n)
    (hd : G.graph.IsRegularOfDegree d) :
    G.graph.edgeFinset.card = n * d / 2 ∧ G.graphᶜ.edgeFinset.card = n * (n - 1 - d) / 2 := by
  have h := G.graph.sum_degrees_eq_twice_card_edges
  have hc := G.graphᶜ.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree_compl, hd.degree_eq, sum_const, card_univ, smul_eq_mul, hn] at h hc
  omega

private theorem copies_regular : ((Graph.cycle 5).copies 2).graph.IsRegularOfDegree 2 := by
  intro v
  change Fin 2 × Fin 5 at v
  have h : ((Graph.cycle 5).copies 2).graph.neighborFinset v =
      ({v.1} : Finset (Fin 2)) ×ˢ (SimpleGraph.cycleGraph 5).neighborFinset v.2 := by
    ext w
    change Fin 2 × Fin 5 at w
    erw [SimpleGraph.mem_neighborFinset, mem_product, mem_singleton,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro hvw
      obtain ⟨htag, hconf⟩ := (Graph.conf_copies (G := Graph.cycle 5) v w).mp (.inr hvw)
      exact ⟨htag.symm, hconf.resolve_left fun eq => hvw.ne (Prod.ext htag eq)⟩
    · rintro ⟨htag, hadj⟩
      have hc := (Graph.conf_copies (G := Graph.cycle 5) v w).mpr ⟨htag.symm, .inr hadj⟩
      exact hc.resolve_left (fun eq => hadj.ne (congrArg Prod.snd eq))
  erw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_product, card_singleton, one_mul,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact SimpleGraph.cycleGraph_degree_three_le (n := 2)

private theorem blowup_regular : ((Graph.cycle 5).blowup 2).graph.IsRegularOfDegree 4 := by
  intro v
  change Fin 5 × Fin 2 at v
  have h : ((Graph.cycle 5).blowup 2).graph.neighborFinset v =
      (SimpleGraph.cycleGraph 5).neighborFinset v.1 ×ˢ (univ : Finset (Fin 2)) := by
    ext w
    change Fin 5 × Fin 2 at w
    erw [SimpleGraph.mem_neighborFinset, mem_product, SimpleGraph.mem_neighborFinset]
    constructor
    · intro hvw
      have hc := (Graph.conf_blowup (G := Graph.cycle 5) v w).mp (.inr hvw)
      exact ⟨hc.resolve_right hvw.ne, mem_univ _⟩
    · rintro ⟨hadj, _⟩
      have hc := (Graph.conf_blowup (G := Graph.cycle 5) v w).mpr (.inl hadj)
      exact hc.resolve_left (fun eq => hadj.ne (congrArg Prod.fst eq))
  erw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_product, card_univ,
    SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin]
  erw [SimpleGraph.cycleGraph_degree_three_le (n := 2)]

theorem figure_pair_counts :
    ((Graph.cycle 5).copies 2).graph.edgeFinset.card = 10 ∧
    ((Graph.cycle 5).copies 2).graphᶜ.edgeFinset.card = 35 ∧
    ((Graph.cycle 5).blowup 2).graph.edgeFinset.card = 20 ∧
    ((Graph.cycle 5).blowup 2).graphᶜ.edgeFinset.card = 25 := by
  have hl := regular_counts _ 10 _ (by change Fintype.card (Fin 2 × Fin 5) = 10; simp)
    copies_regular
  have hr := regular_counts _ 10 _ (by change Fintype.card (Fin 5 × Fin 2) = 10; simp)
    blowup_regular
  exact ⟨hl.1, hl.2, hr⟩

end GraphSpectrum
