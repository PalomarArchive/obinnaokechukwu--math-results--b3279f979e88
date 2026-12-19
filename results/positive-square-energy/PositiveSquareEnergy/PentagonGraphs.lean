module

public import PositiveSquareEnergy.TwoCycles
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

@[expose] public section

/-!
# Two pentagons joined by a bridge or by a new center

The graph in `fig:cores` has one direct bridge. For the sharpness
construction of `prop:two` its subdivision vertex carries any number
of new leaves, including the single leaf of `fig:leaf`.
-/

namespace PositiveSquareEnergy

open SimpleGraph

/-- The two pentagons in `fig:cores`, joined at their zero labels. -/
def jStar : SimpleGraph (Fin 5 ⊕ Fin 5) :=
  (cycleGraph 5 ⊕g cycleGraph 5) ⊔ edge (.inl 0) (.inr 0)

instance jStarDecidableAdj : DecidableRel jStar.Adj := by
  rintro (i | i) (j | j) <;> simp [jStar, edge_adj] <;> infer_instance

/-- Neighbors of the subdivision vertex among the two pentagons and leaf labels. -/
def pentagonJoin {r : ℕ} : (Fin 5 ⊕ Fin 5) ⊕ Fin r → Prop
  | .inl (.inl i) | .inl (.inr i) => i = 0
  | .inr _ => True

/-- Subdivide the bridge of `jStar` once and attach `r` leaves to the new vertex. -/
def pentagonLeaves (r : ℕ) : SimpleGraph (Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr v | .inr v, .inl _ => pentagonJoin v
    | .inr i, .inr j => ((cycleGraph 5 ⊕g cycleGraph 5) ⊕g (⊥ : SimpleGraph (Fin r))).Adj i j
  symm.symm
    | .inr _, .inr _ => SimpleGraph.adj_symm _
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => SimpleGraph.irrefl _

instance pentagonLeavesDecidableAdj (r : ℕ) : DecidableRel (pentagonLeaves r).Adj := by
  rintro (_ | ((i | i) | i)) (_ | ((j | j) | j)) <;>
    simp [pentagonLeaves, pentagonJoin] <;> infer_instance

theorem jStar_adj_left (i j : Fin 5) :
    jStar.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := by
  simp [jStar, edge_adj]

theorem jStar_adj_right (i j : Fin 5) :
    jStar.Adj (.inr i) (.inr j) ↔ (cycleGraph 5).Adj i j := by
  simp [jStar, edge_adj]

theorem jStar_adj_cross (i j : Fin 5) :
    jStar.Adj (.inl i) (.inr j) ↔ i = 0 ∧ j = 0 := by
  simp [jStar, edge_adj]

theorem jStar_bridge : jStar.IsBridge s(.inl 0, .inr 0) := by
  exact isBridge_sup_edge.mpr (IsBridge.of_not_reachable (not_reachable_sum_inl_inr _ _))

private theorem card_pentagon_neighbors (i : Fin 5) :
    (Finset.univ.filter fun j => (cycleGraph 5).Adj i j).card = 2 := by
  have h := (cycleGraph 5).degree_eq_sum_if_adj (R := ℕ) i
  rw [Nat.cast_id, cycleGraph_degree_three_le (n := 2)] at h
  simpa using h.symm

theorem jStar_degree_left (i : Fin 5) :
    jStar.degree (.inl i) = 2 + if i = 0 then 1 else 0 := by
  have h := jStar.degree_eq_sum_if_adj (R := ℕ) (.inl i)
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  rw [h]
  by_cases hi : i = 0 <;> simp [jStar_adj_left, jStar_adj_cross, hi, card_pentagon_neighbors]

theorem jStar_degree_right (i : Fin 5) :
    jStar.degree (.inr i) = 2 + if i = 0 then 1 else 0 := by
  have h := jStar.degree_eq_sum_if_adj (R := ℕ) (.inr i)
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  rw [h]
  have hrl (i j : Fin 5) : jStar.Adj (.inr i) (.inl j) ↔ j = 0 ∧ i = 0 :=
    (jStar.adj_comm _ _).trans (jStar_adj_cross j i)
  by_cases hi : i = 0 <;> simp [jStar_adj_right, hrl, hi, card_pentagon_neighbors]

theorem jStar_card_vertices : Fintype.card (Fin 5 ⊕ Fin 5) = 10 := by
  simp

theorem jStar_card_edges : jStar.edgeFinset.card = 11 := by
  have h := jStar.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp [jStar_degree_left, jStar_degree_right, Finset.sum_add_distrib] at h
  omega

theorem jStar_connected : jStar.Connected := by
  exact Connected.sum_sup_edge (connected_cycleGraph_add_one (n := 4))
    (connected_cycleGraph_add_one (n := 4))

/-- Vertex-disjoint embedded pentagons supply both cycles at cycle rank two. -/
theorem exactlyTwoCycles_of_pentagon_embeddings {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (f g : cycleGraph 5 ↪g G) (hd : ∀ i j, f i ≠ g j) : ExactlyTwoCycles G := by
  let p : (cycleGraph 5).Walk 0 0 := cycleGraph.cycle 2
  have hp : p.IsCycle := cycleGraph.isCycle_cycle
  have hf : (p.map f.toHom).IsCycle := hp.map (f := f.toHom) f.injective
  have hg : (p.map g.toHom).IsCycle := hp.map (f := g.toHom) g.injective
  refine exactlyTwoCycles_of_disjoint hc hm ⟨_, _, hf, rfl⟩ ⟨_, _, hg, rfl⟩ ?_
  rw [Walk.edgeSet_map, Walk.edgeSet_map, Set.disjoint_left]
  rintro _ ⟨⟨i, j⟩, _, rfl⟩ ⟨⟨k, l⟩, _, he⟩
  change s(g k, g l) = s(f i, f j) at he
  rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, _⟩
  · exact hd i k he.symm
  · exact hd j k he.symm

theorem jStar_exactlyTwoCycles : ExactlyTwoCycles jStar := by
  let f : cycleGraph 5 ↪g jStar :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {i j} => jStar_adj_left i j⟩
  let g : cycleGraph 5 ↪g jStar :=
    ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {i j} => jStar_adj_right i j⟩
  exact exactlyTwoCycles_of_pentagon_embeddings jStar_connected
    (by rw [jStar_card_edges, jStar_card_vertices]) f g (by intros; simp [f, g])

variable (r : ℕ)

theorem pentagonLeaves_adj_interior (i j : (Fin 5 ⊕ Fin 5) ⊕ Fin r) :
    (pentagonLeaves r).Adj (.inr i) (.inr j) ↔
      ((cycleGraph 5 ⊕g cycleGraph 5) ⊕g (⊥ : SimpleGraph (Fin r))).Adj i j := by
  exact Iff.rfl

theorem pentagonLeaves_adj_center (i : (Fin 5 ⊕ Fin 5) ⊕ Fin r) :
    (pentagonLeaves r).Adj (.inl ()) (.inr i) ↔ pentagonJoin i := by
  exact Iff.rfl

theorem pentagonLeaves_adj_leaf (i : Fin r) (x : Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) :
    (pentagonLeaves r).Adj (.inr (.inr i)) x ↔ x = .inl () := by
  rcases x with _ | (i | i) <;> simp [pentagonLeaves, pentagonJoin]

theorem pentagonLeaves_degree_center :
    (pentagonLeaves r).degree (.inl ()) = 2 + r := by
  have h := (pentagonLeaves r).degree_eq_sum_if_adj (R := ℕ) (.inl ())
  rw [Nat.cast_id, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  rw [h]
  simp [pentagonLeaves_adj_center, pentagonJoin]

theorem pentagonLeaves_degree_leaf (i : Fin r) :
    (pentagonLeaves r).degree (.inr (.inr i)) = 1 := by
  have h := (pentagonLeaves r).degree_eq_sum_if_adj (R := ℕ) (.inr (.inr i))
  simpa [pentagonLeaves_adj_leaf] using h

theorem pentagonLeaves_degree_pentagon (i : Fin 5 ⊕ Fin 5) :
    (pentagonLeaves r).degree (.inr (.inl i)) = jStar.degree i := by
  have h := (pentagonLeaves r).degree_eq_sum_if_adj (R := ℕ) (.inr (.inl i))
  rw [Nat.cast_id, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  rw [h]
  rcases i with i | i <;>
    simp [pentagonLeaves, pentagonJoin, jStar_degree_left, jStar_degree_right,
      card_pentagon_neighbors, add_comm]

theorem pentagonLeaves_card_vertices :
    Fintype.card (Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) = 11 + r := by
  simp; omega

theorem pentagonLeaves_card_edges : (pentagonLeaves r).edgeFinset.card = 12 + r := by
  have h := (pentagonLeaves r).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [pentagonLeaves_degree_pentagon, pentagonLeaves_degree_leaf,
    jStar.sum_degrees_eq_twice_card_edges, jStar_card_edges] at h
  simp [pentagonLeaves_degree_center] at h
  omega

private def leftPentagon : cycleGraph 5 ↪g pentagonLeaves r where
  toFun i := .inr (.inl (.inl i))
  inj' := by intro i j h; simpa using h
  map_rel_iff' := Iff.rfl

private def rightPentagon : cycleGraph 5 ↪g pentagonLeaves r where
  toFun i := .inr (.inl (.inr i))
  inj' := by intro i j h; simpa using h
  map_rel_iff' := Iff.rfl

theorem pentagonLeaves_connected : (pentagonLeaves r).Connected := by
  have h : ∀ x, (pentagonLeaves r).Reachable (.inl ()) x := by
    rintro (_ | ((i | i) | i))
    · exact Reachable.rfl
    · have ha : (pentagonLeaves r).Adj (.inl ()) (leftPentagon r 0) := by
        change (0 : Fin 5) = 0
        rfl
      exact ha.reachable.trans ((preconnected_cycleGraph 0 i).map (leftPentagon r).toHom)
    · have ha : (pentagonLeaves r).Adj (.inl ()) (rightPentagon r 0) := by
        change (0 : Fin 5) = 0
        rfl
      exact ha.reachable.trans ((preconnected_cycleGraph 0 i).map (rightPentagon r).toHom)
    · exact Adj.reachable (adj_symm _ ((pentagonLeaves_adj_leaf r i _).mpr rfl))
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem pentagonLeaves_exactlyTwoCycles : ExactlyTwoCycles (pentagonLeaves r) := by
  apply exactlyTwoCycles_of_pentagon_embeddings (pentagonLeaves_connected r) _
    (leftPentagon r) (rightPentagon r)
  · intro i j he
    change (Sum.inr (.inl (.inl i)) : Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin r)) =
      .inr (.inl (.inr j)) at he
    cases he
  · rw [pentagonLeaves_card_edges, pentagonLeaves_card_vertices]
    omega

theorem pentagonLeaves_one :
    Fintype.card (Unit ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Fin 1)) = 12 ∧
      (pentagonLeaves 1).edgeFinset.card = 13 ∧
      (pentagonLeaves 1).degree (.inl ()) = 3 ∧
      (pentagonLeaves 1).degree (.inr (.inr 0)) = 1 ∧
      ∀ x, (pentagonLeaves 1).Adj (.inr (.inr 0)) x ↔ x = .inl () := by
  exact ⟨pentagonLeaves_card_vertices 1, pentagonLeaves_card_edges 1,
    pentagonLeaves_degree_center 1, pentagonLeaves_degree_leaf 1 0, pentagonLeaves_adj_leaf 1 0⟩

end PositiveSquareEnergy
