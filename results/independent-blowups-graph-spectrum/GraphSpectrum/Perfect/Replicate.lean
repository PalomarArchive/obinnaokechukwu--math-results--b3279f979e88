module

public import GraphSpectrum.Perfect.Coloring

@[expose] public section

/-! # Adjacent replication preserves perfection (§6)

Restricting to a subset of replicas leaves a different number above each
original vertex. Every clique of original vertices lifts to a clique of
all their remaining copies. Use the resulting palette bound, then match
each fiber bijectively with its colors.
-/

noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum

/-- Replace x by a clique of a(x) twins; zero deletes that vertex. -/
def Graph.replicate (G : Graph) (a : G.V → ℕ) : Graph :=
  ⟨(Σ x : G.V, Fin (a x)), inferInstance, SimpleGraph.fromRel (fun u v => G.conf u.1 v.1)⟩

theorem Graph.replicate_adj {G : Graph} {a : G.V → ℕ} (u v : Σ x : G.V, Fin (a x)) :
    (G.replicate a).graph.Adj u v ↔ u ≠ v ∧ G.conf u.1 v.1 := by
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, conf_symm h⟩
  · exact fun h => ⟨h.1, Or.inl h.2⟩

namespace Replication
variable {G : Graph} {a : G.V → ℕ}

/-- Copy indices above x that remain in the induced subgraph on S. -/
abbrev Surviving (S : Set (Σ x : G.V, Fin (a x))) (x : G.V) :=
  {i : Fin (a x) // (⟨x,i⟩ : Σ x, Fin (a x)) ∈ S}

theorem induced_budget (S : Set (Σ x : G.V, Fin (a x))) :
    Budget G (fun x => Fintype.card (Surviving S x))
      ((G.replicate a).graph.induce S).cliqueNum := by
  intro C hC
  let T := Σ x : C, Surviving S x.val
  let e : T → S := fun t => ⟨⟨t.1.val,t.2.val⟩,t.2.property⟩
  have hi : Function.Injective e := by
    rintro ⟨⟨x, hx⟩, ⟨i, hi⟩⟩ ⟨⟨y, hy⟩, ⟨j, hj⟩⟩ he
    have he' : (⟨x,i⟩ : Σ z, Fin (a z)) = ⟨y,j⟩ := congrArg Subtype.val he
    obtain ⟨rfl,hij⟩ := Sigma.mk.inj he'
    have : i = j := eq_of_heq hij
    subst j
    rfl
  have hcl : ((G.replicate a).graph.induce S).IsClique (univ.image e) := by
    intro u hu v hv hne
    obtain ⟨s, _, rfl⟩ := mem_image.mp hu
    obtain ⟨t, _, rfl⟩ := mem_image.mp hv
    refine SimpleGraph.induce_adj.mpr ((Graph.replicate_adj _ _).mpr ⟨?_, ?_⟩)
    · exact fun eq => hne (Subtype.ext eq)
    · by_cases eq : s.1.val = t.1.val
      · exact Or.inl eq
      · exact Or.inr (hC s.1.property t.1.property eq)
  have hbound := hcl.card_le_cliqueNum
  rw [card_image_of_injective _ hi, card_univ] at hbound
  rw [← sum_coe_sort]
  simpa only [T, Fintype.card_sigma] using hbound

theorem induced_colorable (S : Set (Σ x : G.V, Fin (a x))) {q : ℕ}
    (h : Coloring G (fun x => Fintype.card (Surviving S x)) q) :
    ((G.replicate a).graph.induce S).Colorable q := by
  obtain ⟨c, hc, he⟩ := h
  let E (x : G.V) : Surviving S x ≃ {j : Fin q // x ∈ c j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype (fun j : Fin q => x ∈ c j)]
      simpa only [sum_boole, Nat.cast_id] using (he x).symm)
  let f (v : S) : Fin q := (E v.1.1 ⟨v.1.2,v.property⟩).1
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ hxy heq
  change (E x ⟨i,hi⟩).1 = (E y ⟨j,hj⟩).1 at heq
  obtain ⟨hne, hconf⟩ := (Graph.replicate_adj (G := G) (a := a) ⟨x,i⟩ ⟨y,j⟩).mp
    (SimpleGraph.induce_adj.mp hxy)
  change G.conf x y at hconf
  by_cases hbase : x = y
  · subst y
    have hidx : i = j := congrArg Subtype.val ((E x).injective (Subtype.ext heq))
    exact hne (congrArg (Sigma.mk x) hidx)
  · have hy : y ∈ c (E x ⟨i,hi⟩).1 := by
      rw [heq]
      exact (E y ⟨j,hj⟩).property
    exact hc _ (E x ⟨i,hi⟩).property hy hbase (hconf.resolve_left hbase)

end Replication

/-- Lovász replication, allowing any number of copies of each vertex. -/
theorem perfect_replicate (G : Graph) (h : G.Perfect) (a : G.V → ℕ) :
    (G.replicate a).Perfect := by
  intro S
  exact Replication.induced_colorable S
    (Replication.replication h (Replication.induced_budget S))

end GraphSpectrum
