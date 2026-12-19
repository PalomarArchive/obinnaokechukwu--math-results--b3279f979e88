module

public import GraphSpectrum.Parameters
public import GraphSpectrum.Comparison

@[expose] public section

/-!
# Complement dictionary (§2)

The lexicographic factor order is unchanged by complementation.
For the complete inner graph this identifies the labels used in the
fractional construction with actual graph homomorphisms.
-/
namespace GraphSpectrum.Conventions
universe u

theorem complement (G : Graph) (x y : G.V) : G.graphᶜ.Adj x y ↔ ¬ G.conf x y := by
  rw [SimpleGraph.compl_adj, Graph.conf, not_or]

theorem join_left (G H : Graph) (x y : G.V) :
    (G.add H).graphᶜ.Adj (Sum.inl x) (Sum.inl y) ↔ G.graphᶜ.Adj x y := by
  exact (complement (G.add H) (.inl x) (.inl y)).trans
    ((not_congr (Graph.conf_add_ll (G := G) (H := H) x y)).trans (complement G x y).symm)

theorem join_right (G H : Graph) (x y : H.V) :
    (G.add H).graphᶜ.Adj (Sum.inr x) (Sum.inr y) ↔ H.graphᶜ.Adj x y := by
  exact (complement (G.add H) (.inr x) (.inr y)).trans
    ((not_congr (Graph.conf_add_rr (G := G) (H := H) x y)).trans (complement H x y).symm)

theorem join_cross (G H : Graph) (x : G.V) (y : H.V) :
    (G.add H).graphᶜ.Adj (Sum.inl x) (Sum.inr y) := by
  exact (complement _ _ _).2 (Graph.not_conf_add_lr x y)

theorem disjunctive (G H : Graph) (x y : G.V × H.V) :
    (G.strong H).graphᶜ.Adj x y ↔ G.graphᶜ.Adj x.1 y.1 ∨ H.graphᶜ.Adj x.2 y.2 := by
  refine ((complement (G.strong H) x y).trans
    (not_congr (Graph.conf_strong (G := G) (H := H) x y))).trans ?_
  rw [complement, complement, not_and_or]

theorem lex (G H : Graph) (x y : G.V × H.V) :
    (G.lex H).graphᶜ.Adj x y ↔ G.graphᶜ.Adj x.1 y.1 ∨
      (x.1 = y.1 ∧ H.graphᶜ.Adj x.2 y.2) := by
  refine ((complement (G.lex H) x y).trans
    (not_congr (Graph.conf_lex (G := G) (H := H) x y))).trans ?_
  rw [complement, complement]
  by_cases e : x.1 = y.1
  · simp [e]
  · simp [Graph.conf, e]

theorem complete_inner (G : Graph) (e : ℕ) (x y : G.V × Fin e) :
    (G.blowup e).graphᶜ.Adj x y ↔ G.graphᶜ.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  refine (lex G (Graph.edgeless e) x y).trans ?_
  have hi := (complement (Graph.edgeless e) x.2 y.2).trans
    (not_congr (Graph.conf_edgeless x.2 y.2))
  exact or_congr Iff.rfl (and_congr_right' hi)

theorem labels_iff (F : Fritz.Family.{u}) (G : Graph) (j e : ℕ) :
    Fritz.Labels F G j e ↔ Nonempty ((G.blowup e).graphᶜ.Hom (F.T j)) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨⟨fun x => a x.1 x.2, fun {x y} h =>
      ha _ _ _ _ ((complete_inner G e x y).1 h)⟩⟩
  · rintro ⟨a⟩
    exact ⟨fun x i => a (x,i), fun x y i k h =>
      a.map_rel' ((complete_inner G e (x,i) (y,k)).2 h)⟩

end GraphSpectrum.Conventions
