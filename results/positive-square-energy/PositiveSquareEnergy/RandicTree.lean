module

public import PositiveSquareEnergy.PathLeaves
public import PositiveSquareEnergy.RandicDefect

@[expose] public section

/-! # The sharp Randić index bound on trees

A leaf charges its unique incident edge. In a connected graph of order
at least three this charge never counts the same edge twice.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

private theorem leaf_difference_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by simpa using h))

theorem leaf_defect_pos : 0 < (1 - 1 / Real.sqrt 2) ^ 2 :=
  pow_pos leaf_difference_pos _

theorem twice_leaf_defect : 2 * (1 - 1 / Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  rw [h]
  nlinarith

private noncomputable def leafCharge (d : ℕ) : ℝ :=
  if d = 1 then (1 - 1 / Real.sqrt 2) ^ 2 else 0

private theorem leafCharge_le {d : ℕ} (hd : 2 ≤ d) :
    leafCharge 1 + leafCharge d ≤ (1 - 1 / Real.sqrt (d : ℝ)) ^ 2 := by
  have hs : Real.sqrt 2 ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have h := sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hs) (1 : ℝ)
  simp only [leafCharge, ite_eq_right (show d ≠ 1 by omega), add_zero]
  exact (sq_le_sq₀ leaf_difference_pos.le (leaf_difference_pos.le.trans h)).mpr h

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem sum_leafCharge (G : SimpleGraph V) [DecidableRel G.Adj] :
    (leafCount G : ℝ) * (1 - 1 / Real.sqrt 2) ^ 2 =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun i j => leafCharge (G.degree i) + leafCharge (G.degree j), fun _ _ => add_comm _ _⟩ e := by
  rw [sum_edges_add_eq_sum_degree_mul G (fun i => leafCharge (G.degree i)), leafCount,
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : G.degree i = 1 <;> simp [leafCharge, hi]

private theorem defect_of_connected (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 2 * randicIndex G =
      ∑ e ∈ G.edgeFinset, edgeDegreeDefect G e := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact randic_defect G fun i => (G.degree_pos i).mp (hc.preconnected.degree_pos_of_nontrivial i)

theorem leafCount_mul_defect_le (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (leafCount G : ℝ) * (1 - 1 / Real.sqrt 2) ^ 2 ≤
      (Fintype.card V : ℝ) - 2 * randicIndex G := by
  rw [sum_leafCharge G, defect_of_connected hc hn]
  refine sum_le_sum fun e he => ?_
  obtain ⟨u, v⟩ := e
  have ha : G.Adj u v := mem_edgeFinset.mp he
  change leafCharge (G.degree u) + leafCharge (G.degree v) ≤ edgeDegreeDefect G s(u, v)
  by_cases hu : G.degree u = 1
  · rw [edgeDegreeDefect_mk, hu, Nat.cast_one, Real.sqrt_one, div_one]
    exact leafCharge_le (two_le_degree_of_adj_leaf hc hn ha hu)
  by_cases hv : G.degree v = 1
  · rw [edgeDegreeDefect_mk, hv, Nat.cast_one, Real.sqrt_one, div_one, sub_sq_comm, add_comm]
    exact leafCharge_le (two_le_degree_of_adj_leaf hc hn ha.symm hv)
  simpa [leafCharge, hu, hv] using edgeDegreeDefect_nonneg G s(u, v)

theorem leafCount_mul_defect_eq (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hd : ∀ v, G.degree v ≤ 2) :
    (leafCount G : ℝ) * (1 - 1 / Real.sqrt 2) ^ 2 =
      (Fintype.card V : ℝ) - 2 * randicIndex G := by
  rw [sum_leafCharge G, defect_of_connected hc hn]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨u, v⟩ := e
  have ha : G.Adj u v := mem_edgeFinset.mp he
  change leafCharge (G.degree u) + leafCharge (G.degree v) = edgeDegreeDefect G s(u, v)
  rw [edgeDegreeDefect_mk]
  by_cases hu : G.degree u = 1
  · have hv := le_antisymm (hd v) (two_le_degree_of_adj_leaf hc hn ha hu)
    simp [leafCharge, hu, hv]
  have hu' : G.degree u = 2 := by have := hd u; have := ha.degree_pos_left; omega
  by_cases hv : G.degree v = 1
  · rw [sub_sq_comm]
    simp [leafCharge, hu', hv]
  have hv' : G.degree v = 2 := by have := hd v; have := ha.degree_pos_right; omega
  simp [leafCharge, hu', hv']

theorem twice_randicIndex_le_of_isTree (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 * randicIndex G ≤ (Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2 := by
  have hl : (2 : ℝ) ≤ leafCount G := by exact_mod_cast two_le_leafCount_of_isTree ht hn
  have h := (mul_le_mul_of_nonneg_right hl leaf_defect_pos.le).trans
    (leafCount_mul_defect_le ht.connected hn)
  linarith [twice_leaf_defect]

theorem twice_randicIndex_eq_of_path (hn : 3 ≤ Fintype.card V)
    (e : pathGraph (Fintype.card V) ≃g G) :
    2 * randicIndex G = (Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2 := by
  obtain ⟨ht, hl, hd⟩ := isTree_leafCount_degree_of_path hn e
  have h := leafCount_mul_defect_eq ht.connected hn hd
  rw [hl, Nat.cast_ofNat, twice_leaf_defect] at h
  linarith

theorem twice_randicIndex_eq_iff_path (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 * randicIndex G = (Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2 ↔
      Nonempty (pathGraph (Fintype.card V) ≃g G) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => twice_randicIndex_eq_of_path hn e⟩
  apply path_iso_of_isTree_of_leafCount_le_two ht hn
  have hl : (leafCount G : ℝ) ≤ 2 := by
    apply le_of_mul_le_mul_right _ leaf_defect_pos
    rw [twice_leaf_defect]
    exact (leafCount_mul_defect_le ht.connected hn).trans (by linarith)
  exact_mod_cast hl

end PositiveSquareEnergy
