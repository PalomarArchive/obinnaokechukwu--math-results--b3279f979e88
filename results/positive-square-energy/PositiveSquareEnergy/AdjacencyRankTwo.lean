module

public import PositiveSquareEnergy.NonisolatedBipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Rank two and the complete bipartite support

At an edge uv, vanishing three by three minors express every row of
the adjacency matrix in terms of the rows at u and v. On a triangle-free
graph each nonzero row then belongs to one of two classes.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix

variable {V : Type*} (G : SimpleGraph V)

variable [Fintype V] [DecidableRel G.Adj]

/-- Read the two row coefficients from the columns at the ends of an edge. -/
theorem adjacency_row_of_rank_le_two (hr : (G.adjMatrix ℂ).rank ≤ 2) {u v : V}
    (h : G.Adj u v) (w z : V) :
    G.adjMatrix ℂ w z = G.adjMatrix ℂ w v * G.adjMatrix ℂ u z +
      G.adjMatrix ℂ w u * G.adjMatrix ℂ v z := by
  let A := G.adjMatrix ℂ
  have hr' : (A.submatrix ![u,v,w] ![u,v,z]).rank ≤ 2 :=
    (A.rank_submatrix_le _ _).trans hr
  have hd : (A.submatrix ![u,v,w] ![u,v,z]).det = 0 := by
    by_contra hn
    rw [rank_of_det_ne_zero hn, Fintype.card_fin] at hr'
    omega
  have hdiag (i : V) : A i i = 0 := by simp [A]
  have huv : A u v = 1 := by simp [A, h]
  have hvu : A v u = 1 := by simp [A, h.symm]
  rw [Matrix.det_fin_three] at hd
  simp only [Matrix.submatrix_apply] at hd
  simp [hdiag, huv, hvu] at hd
  change A w z = A w v * A u z + A w u * A v z
  linear_combination -hd

theorem adjacency_iff_of_rank_le_two (hr : (G.adjMatrix ℂ).rank ≤ 2) {u v : V}
    (h : G.Adj u v) (w z : V) :
    G.Adj w z ↔ (G.Adj w v ∧ G.Adj u z) ∨ (G.Adj w u ∧ G.Adj v z) := by
  have he : G.Adj w z ↔ G.adjMatrix ℂ w z ≠ 0 := by simp
  rw [he, adjacency_row_of_rank_le_two G hr h]
  by_cases h₁ : G.Adj w v <;> by_cases h₂ : G.Adj u z <;>
    by_cases h₃ : G.Adj w u <;> by_cases h₄ : G.Adj v z <;>
    norm_num [adjMatrix_apply, h₁, h₂, h₃, h₄]

/-- The two nonzero row classes become the parts of the actual induced support. -/
theorem completeBipartiteSupport_of_rank_le_two (hf : G.CliqueFree 3)
    (hm : 0 < G.edgeFinset.card) (hr : (G.adjMatrix ℂ).rank ≤ 2) :
    HasCompleteBipartiteSupport G := by
  classical
  obtain ⟨⟨u, v⟩, he⟩ := card_pos.mp hm
  have h : G.Adj u v := mem_edgeFinset.mp he
  let S := {x : V // ¬G.IsIsolated x}
  let p (x : S) := G.Adj x.val v
  have hpart (x : S) : G.Adj x.val u ↔ ¬p x := by
    constructor
    · intro hx hv
      exact hf _ (is3Clique_triple_iff.mpr ⟨hx, hv, h⟩)
    · intro hx
      obtain ⟨z, hz⟩ := G.exists_adj_iff_not_isIsolated.mpr x.prop
      have hf' := (adjacency_iff_of_rank_le_two G hr h x.val z).mp hz
      exact (hf'.resolve_left (fun hi => hx hi.1)).1
  have hadj (x y : S) : G.Adj x.val y.val ↔ (p x ∧ ¬p y) ∨ (¬p x ∧ p y) := by
    rw [adjacency_iff_of_rank_le_two G hr h, G.adj_comm u y.val, G.adj_comm v y.val,
      hpart, hpart]
  let L := {x : S // p x}
  let R := {x : S // ¬p x}
  have hl : Nonempty L := ⟨⟨⟨u, h.not_isIsolated_left⟩, h⟩⟩
  have hr' : Nonempty R := ⟨⟨⟨v, h.not_isIsolated_right⟩, G.loopless.irrefl v⟩⟩
  let iso : completeBipartiteGraph L R ≃g G.induce {x | ¬G.IsIsolated x} :=
    { toEquiv := Equiv.sumCompl p
      map_rel_iff' := by
        intro x y
        change G.Adj ((Equiv.sumCompl p) x).val ((Equiv.sumCompl p) y).val ↔ _
        rw [hadj]
        rcases x with x | x <;> rcases y with y | y <;>
          (change (p x.val ∧ ¬p y.val ∨ ¬p x.val ∧ p y.val) ↔ _
           simp [x.prop, y.prop]) }
  refine ⟨Fintype.card L, Fintype.card R, Fintype.card_pos, Fintype.card_pos, ?_⟩
  exact ⟨iso.symm.trans (completeBipartiteGraphCongr (Fintype.equivFin L) (Fintype.equivFin R))⟩

end PositiveSquareEnergy
