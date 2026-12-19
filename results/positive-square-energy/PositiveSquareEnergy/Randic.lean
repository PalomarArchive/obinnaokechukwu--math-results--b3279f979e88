module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.Basic

@[expose] public section

/-! # The Randić index and reciprocal edge weights

The sum is over unordered edges only. Isolated vertices require no
convention for dividing by their degree, since they meet no edge.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeDegreeRoot_mk (u v : V) :
    edgeDegreeRoot G s(u, v) = Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
  rfl

theorem edgeDegreeRoot_pos {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    0 < edgeDegreeRoot G e := by
  obtain ⟨u, v⟩ := e
  have ha : G.Adj u v := mem_edgeFinset.mp he
  rw [edgeDegreeRoot_mk]
  exact Real.sqrt_pos_of_pos (mul_pos (Nat.cast_pos.mpr ha.degree_pos_left)
    (Nat.cast_pos.mpr ha.degree_pos_right))

theorem randicIndex_nonneg : 0 ≤ randicIndex G := by
  exact sum_nonneg fun _ he => (one_div_pos.mpr (edgeDegreeRoot_pos G he)).le

theorem randicIndex_eq_zero_of_card_edges_eq_zero (hm : G.edgeFinset.card = 0) :
    randicIndex G = 0 := by
  rw [randicIndex, card_eq_zero.mp hm, sum_empty]

theorem randicIndex_pos (hm : 0 < G.edgeFinset.card) : 0 < randicIndex G := by
  exact sum_pos (fun _ he => one_div_pos.mpr (edgeDegreeRoot_pos G he)) (card_pos.mp hm)

theorem sum_edgeDegreeRoot_pos (hm : 0 < G.edgeFinset.card) :
    0 < ∑ e ∈ G.edgeFinset, edgeDegreeRoot G e := by
  exact sum_pos (fun _ he => edgeDegreeRoot_pos G he) (card_pos.mp hm)

theorem card_edges_sq_div_randicIndex_le_sum (hm : 0 < G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 2 / randicIndex G ≤
      ∑ e ∈ G.edgeFinset, edgeDegreeRoot G e := by
  rw [div_le_iff₀ (randicIndex_pos G hm), randicIndex]
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul G.edgeFinset
    (r := fun _ => (1 : ℝ)) (f := edgeDegreeRoot G) (g := fun e => 1 / edgeDegreeRoot G e)
    (fun _ he => (edgeDegreeRoot_pos G he).le)
    (fun _ he => (one_div_pos.mpr (edgeDegreeRoot_pos G he)).le) (by
      intro e he
      rw [one_pow, mul_one_div, div_self (edgeDegreeRoot_pos G he).ne'])
  simpa using hc

end PositiveSquareEnergy
