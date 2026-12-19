module

public import PositiveSquareEnergy.RandicLower
public import PositiveSquareEnergy.CompleteSpectrum

@[expose] public section

/-! # The sharp Randić ratio theorem

For every connected graph of order at least three the path attains the
lower endpoint, and the complete graph attains the upper endpoint.
The upper estimate only needs a positive edge count.
-/

namespace PositiveSquareEnergy

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem two_le_card_of_edge (hm : 0 < G.edgeFinset.card) : 2 ≤ Fintype.card V := by
  obtain ⟨⟨u, v⟩, he⟩ := Finset.card_pos.mp hm
  have ha : G.Adj u v := mem_edgeFinset.mp he
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨u, v, ha.ne⟩

theorem randic_ratio_upper_chain (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) / randicIndex G ≤
      largestAdjEigenvalue G * Real.sqrt (graphPositiveEnergy G) / (G.edgeFinset.card : ℝ) ∧
    largestAdjEigenvalue G * Real.sqrt (graphPositiveEnergy G) / (G.edgeFinset.card : ℝ) ≤
      graphPositiveEnergy G / (G.edgeFinset.card : ℝ) := by
  have hm' : 0 < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hm
  have hs := largestAdjEigenvalue_le_sqrt_energy G hm
  have hp := Real.sqrt_pos.mp ((largestAdjEigenvalue_pos G hm).trans_le hs)
  constructor
  · rw [div_le_div_iff₀ (randicIndex_pos G hm) hm']
    linarith only [mul_le_mul_of_nonneg_left (card_edges_le_randicIndex_mul_largest G hm)
      (Real.sqrt_nonneg (graphPositiveEnergy G))]
  · apply div_le_div_of_nonneg_right _ hm'.le
    simpa only [← pow_two, Real.sq_sqrt hp.le] using
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (graphPositiveEnergy G))

theorem randic_ratio_upper (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) / randicIndex G ≤
      2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast two_le_card_of_edge hm
  obtain ⟨h₁, h₂⟩ := randic_ratio_upper_chain hm
  refine (h₁.trans h₂).trans ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (by linarith : 0 < (Fintype.card V : ℝ))]
  linarith only [card_mul_graphPositiveEnergy_le G hm]

theorem randic_ratio_upper_eq_iff (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) / randicIndex G =
      2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ↔ G = ⊤ := by
  have hn := two_le_card_of_edge hm
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  constructor
  · intro h
    apply complete_of_card_mul_graphPositiveEnergy_eq G hm
    obtain ⟨h₁, h₂⟩ := randic_ratio_upper_chain hm
    have he := h.ge.trans (h₁.trans h₂)
    rw [div_le_div_iff₀ (by linarith : 0 < (Fintype.card V : ℝ)) (Nat.cast_pos.mpr hm)] at he
    exact le_antisymm (card_mul_graphPositiveEnergy_le G hm) (by linarith only [he])
  · intro h
    let canonical := (inferInstance : DecidableRel (⊤ : SimpleGraph V).Adj)
    subst G
    rename_i hdec
    have hcanonical : hdec = canonical := Subsingleton.elim _ _
    subst hdec
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [graphPositiveEnergy_complete V, randicIndex_complete V hn, Real.sqrt_sq (by linarith)]
    ring

/-- Both endpoints and both equality cases of the sharp Randić ratio theorem. -/
theorem randic_ratio (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) ≤
        Real.sqrt (graphPositiveEnergy G) / randicIndex G ∧
    Real.sqrt (graphPositiveEnergy G) / randicIndex G ≤
        2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ∧
    (2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) =
        Real.sqrt (graphPositiveEnergy G) / randicIndex G ↔
          Nonempty (pathGraph (Fintype.card V) ≃g G)) ∧
    (Real.sqrt (graphPositiveEnergy G) / randicIndex G =
        2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ↔ G = ⊤) := by
  have hm := card_edges_pos_of_connected hc (by omega)
  exact ⟨randic_ratio_lower hc hn, randic_ratio_upper hm, randic_ratio_lower_eq_iff hc hn,
    randic_ratio_upper_eq_iff hm⟩

theorem randic_ratio_complete_two :
    Real.sqrt (graphPositiveEnergy (⊤ : SimpleGraph (Fin 2))) / randicIndex (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      1 < 2 / (2 * Real.sqrt 2 - 1) := by
  constructor
  · rw [graphPositiveEnergy_complete, randicIndex_complete _ (by simp)]
    norm_num
  · have hh := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)
    rw [lt_div_iff₀ (by linarith : 0 < 2 * Real.sqrt 2 - 1)]
    linarith [randic_path_margin.1]

end PositiveSquareEnergy
