module

public import PositiveSquareEnergy.Ordinary
public import PositiveSquareEnergy.RandicTree

@[expose] public section

/-! # The lower Randić ratio bound

The path realizes the optimum on trees. Every nontree has a strict
margin from the unicyclic estimate and the higher-rank gap.
-/

namespace PositiveSquareEnergy

open SimpleGraph

theorem randic_path_margin : 0 < 3 - 2 * Real.sqrt 2 ∧ 3 - 2 * Real.sqrt 2 < 1 / 4 := by
  constructor
  · rw [← twice_leaf_defect]
    exact mul_pos two_pos leaf_defect_pos
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]

theorem randic_nontree_margin {n : ℝ} (hn : 3 ≤ n) :
    n - 1 < n - 1 / 4 - 2 * (3 - 2 * Real.sqrt 2) ∧
    n - 1 / 4 - 2 * (3 - 2 * Real.sqrt 2) <
      (n - 1 / 4) * (1 - (3 - 2 * Real.sqrt 2) / n) ^ 2 := by
  obtain ⟨hη, hη'⟩ := randic_path_margin
  refine ⟨by linarith, ?_⟩
  let x := (3 - 2 * Real.sqrt 2) / n
  have hn' : 0 < n := by linarith
  have hx : 0 < x := div_pos hη hn'
  have he : x * n = 3 - 2 * Real.sqrt 2 := div_mul_cancel₀ _ hn'.ne'
  have hq := mul_nonneg (show 0 ≤ n - 1 / 4 by linarith) (sq_nonneg x)
  change _ < (n - 1 / 4) * (1 - x) ^ 2
  linarith only [he, hx, hq]

private theorem strict_ratio_lower {n s r : ℝ} (hn : 3 ≤ n) (hs : n - 1 / 4 < s)
    (hr : 0 < r) (hrn : 2 * r ≤ n) :
    2 * Real.sqrt (n - 1) / (n - 3 + 2 * Real.sqrt 2) < Real.sqrt s / r := by
  let y := 1 - (3 - 2 * Real.sqrt 2) / n
  have hn' : 0 < n := by linarith
  have hy : 0 < y := sub_pos.mpr ((div_lt_one hn').mpr (by linarith [randic_path_margin.2]))
  have he : y * n = n - 3 + 2 * Real.sqrt 2 := by
    unfold y
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    ring
  have hd : 0 < n - 3 + 2 * Real.sqrt 2 := he ▸ mul_pos hy hn'
  have hroot : Real.sqrt (n - 1) < Real.sqrt s * y := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hy.le)).mp
    rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]
    obtain ⟨h₁, h₂⟩ := randic_nontree_margin hn
    exact (h₁.trans h₂).trans_le (mul_le_mul_of_nonneg_right hs.le (sq_nonneg y))
  apply (div_lt_div_iff₀ hd hr).mpr
  calc
    2 * Real.sqrt (n - 1) * r = Real.sqrt (n - 1) * (2 * r) := by ring
    _ < Real.sqrt s * y * (2 * r) := mul_lt_mul_of_pos_right hroot (by positivity)
    _ ≤ Real.sqrt s * y * n := mul_le_mul_of_nonneg_left hrn (by positivity)
    _ = Real.sqrt s * (n - 3 + 2 * Real.sqrt 2) := by rw [mul_assoc, he]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_edges_pos_of_connected (hc : G.Connected) (hn : 2 ≤ Fintype.card V) :
    0 < G.edgeFinset.card := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  omega

variable [DecidableEq V]

theorem graphPositiveEnergy_lower_of_not_isTree (hc : G.Connected) (ht : ¬G.IsTree) :
    (Fintype.card V : ℝ) - pentagonDeficit ≤ graphPositiveEnergy G ∧
      (Fintype.card V : ℝ) - 1 / 4 < graphPositiveEnergy G := by
  suffices h : (Fintype.card V : ℝ) - pentagonDeficit ≤ graphPositiveEnergy G from
    ⟨h, by linarith [pentagonDeficit_lt_nineteen_div_eighty]⟩
  obtain ⟨hz, hu, hh⟩ := ordinary_rank_table hc
  rcases lt_trichotomy G.edgeFinset.card (Fintype.card V) with hm | hm | hm
  · exact (ht (hz (by omega)).1).elim
  · obtain ⟨⟨x, p, hp⟩, h⟩ := hu (by omega)
    obtain ⟨h₁, h₂, h₃⟩ := h x p hp
    by_cases h1 : p.length % 4 = 1
    · exact (h₁ h1).1
    by_cases h3 : p.length % 4 = 3
    · linarith [h₃ h3, one_fifth_lt_pentagonDeficit]
    rw [h₂ (Nat.even_iff.mpr (by omega))]
    linarith [one_fifth_lt_pentagonDeficit]
  · linarith [hh (by omega), one_fifth_lt_pentagonDeficit]

theorem randic_ratio_strict_of_not_isTree (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (ht : ¬G.IsTree) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) <
      Real.sqrt (graphPositiveEnergy G) / randicIndex G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact strict_ratio_lower (by exact_mod_cast hn) (graphPositiveEnergy_lower_of_not_isTree hc ht).2
    (randicIndex_pos G (card_edges_pos_of_connected hc (by omega)))
    (twice_randicIndex_le_card G fun v =>
      (G.degree_pos v).mp (hc.preconnected.degree_pos_of_nontrivial v))

theorem randic_ratio_lower (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) ≤
      Real.sqrt (graphPositiveEnergy G) / randicIndex G := by
  by_cases ht : G.IsTree
  · have hr := randicIndex_pos G (card_edges_pos_of_connected hc (by omega))
    have hb := twice_randicIndex_le_of_isTree ht hn
    have hd := (mul_pos two_pos hr).trans_le hb
    rw [graphPositiveEnergy_of_isTree ht, div_le_div_iff₀ hd hr]
    linarith only [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg ((Fintype.card V : ℝ) - 1))]
  exact (randic_ratio_strict_of_not_isTree hc hn ht).le

theorem randic_ratio_lower_eq_iff (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 3 + 2 * Real.sqrt 2) =
      Real.sqrt (graphPositiveEnergy G) / randicIndex G ↔
        Nonempty (pathGraph (Fintype.card V) ≃g G) := by
  by_cases ht : G.IsTree
  · have hr := randicIndex_pos G (card_edges_pos_of_connected hc (by omega))
    have hd := (mul_pos two_pos hr).trans_le (twice_randicIndex_le_of_isTree ht hn)
    have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hs : 0 < Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_pos_of_pos (by linarith)
    rw [graphPositiveEnergy_of_isTree ht, div_eq_div_iff hd.ne' hr.ne',
      ← twice_randicIndex_eq_iff_path ht hn, mul_comm (2 : ℝ) (Real.sqrt _),
      mul_assoc, mul_right_inj' hs.ne']
  exact iff_of_false (randic_ratio_strict_of_not_isTree hc hn ht).ne
    fun ⟨e⟩ => ht (isTree_leafCount_degree_of_path hn e).1

end PositiveSquareEnergy
