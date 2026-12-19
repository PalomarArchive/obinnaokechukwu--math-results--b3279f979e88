module

public import PositiveSquareEnergy.SeparationEnergy

@[expose] public section

/-!
# A strict rational separation of two graph energy gaps

The two displayed chains in `eq:separate` come from the exact root counts.
The last two lemmas check the rounded value for J* in `rem:finite`
independently of the enumeration mentioned there.
-/

namespace PositiveSquareEnergy

open Real Set

theorem separation_sqrt_bounds :
    2236 / 1000 < √5 ∧ √5 < 2237 / 1000 ∧ 3605 / 1000 < √13 := by
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr ?_,
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr ?_, (Real.lt_sqrt (by norm_num)).mpr ?_⟩
  all_goals norm_num

theorem jStar_gap_eq :
    ∃ c ∈ Ioo (2 : ℝ) (2115 / 1000), separationCubic c = 0 ∧
      graphPositiveEnergy jStar - 10 = 12 - (3 + √5) - (7 - √13) / 2 - c ^ 2 := by
  obtain ⟨c, hc, hr, hs⟩ := graphNegativeEnergy_jStar
  refine ⟨c, hc, hr, ?_⟩
  have h := graph_energy_sum jStar
  rw [jStar_card_edges, hs] at h
  push_cast at h
  linarith

theorem pentagonLeaves_one_gap_eq :
    ∃ d e : ℝ, d ∈ Ioo (842 / 1000) 1 ∧ e ∈ Ioo (2202 / 1000) 3 ∧
      separationQuintic d = 0 ∧ separationQuintic e = 0 ∧
      graphPositiveEnergy (pentagonLeaves 1) - 12 = 14 - 3 * (3 + √5) / 2 - d ^ 2 - e ^ 2 := by
  obtain ⟨d, e, hd, he, hrd, hre, hs⟩ := graphNegativeEnergy_pentagonLeaves_one
  refine ⟨d, e, hd, he, hrd, hre, ?_⟩
  have h := graph_energy_sum (pentagonLeaves 1)
  rw [pentagonLeaves_card_edges, hs] at h
  push_cast at h
  linarith

theorem jStar_gap_lower :
    graphPositiveEnergy jStar - 10 > 12 - (3 + √5) - (7 - √13) / 2 - (2115 / 1000) ^ 2 ∧
    12 - (3 + √5) - (7 - √13) / 2 - (2115 / 1000) ^ 2 > 59 / 100 := by
  obtain ⟨c, hc, _, hgap⟩ := jStar_gap_eq
  rw [hgap]
  obtain ⟨_, hu, hl⟩ := separation_sqrt_bounds
  constructor
  · have hsq := pow_lt_pow_left₀ hc.2 (by linarith [hc.1]) (by decide : 2 ≠ 0)
    linarith
  · linarith

theorem pentagonLeaves_one_gap_upper :
    graphPositiveEnergy (pentagonLeaves 1) - 12 <
      14 - 3 * (3 + √5) / 2 - (842 / 1000) ^ 2 - (2202 / 1000) ^ 2 ∧
    14 - 3 * (3 + √5) / 2 - (842 / 1000) ^ 2 - (2202 / 1000) ^ 2 < 59 / 100 := by
  obtain ⟨d, e, hd, he, _, _, hgap⟩ := pentagonLeaves_one_gap_eq
  rw [hgap]
  have hl := separation_sqrt_bounds.1
  constructor
  · have hd' := pow_lt_pow_left₀ hd.1 (by norm_num) (by decide : 2 ≠ 0)
    have he' := pow_lt_pow_left₀ he.1 (by norm_num) (by decide : 2 ≠ 0)
    linarith
  · linarith

/-- The strict comparisons at the common rational threshold in `eq:separate`. -/
theorem separation :
    graphPositiveEnergy (pentagonLeaves 1) - 12 < 59 / 100 ∧
      59 / 100 < graphPositiveEnergy jStar - 10 := by
  exact ⟨pentagonLeaves_one_gap_upper.1.trans pentagonLeaves_one_gap_upper.2,
    jStar_gap_lower.2.trans jStar_gap_lower.1⟩

theorem separationCubic_positive_enclosure {c : ℝ} (hc : 2 < c) (hr : separationCubic c = 0) :
    2114907541 / 1000000000 < c ∧ c < 2114907542 / 1000000000 := by
  have hm : StrictMonoOn (separationCubic : ℝ → ℝ) (Ici 2) := by
    intro x hx y hy hxy
    have hx' : 2 ≤ x := hx
    have hy' : 2 ≤ y := hy
    have hf : 0 < y ^ 2 + x * y + x ^ 2 - 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
    have h := mul_pos (sub_pos.mpr hxy) hf
    unfold separationCubic
    linarith
  constructor
  · apply (hm.lt_iff_lt (by norm_num : (2114907541 / 1000000000 : ℝ) ∈ Ici 2) hc.le).mp
    rw [hr]
    norm_num [separationCubic]
  · apply (hm.lt_iff_lt hc.le (by norm_num : (2114907542 / 1000000000 : ℝ) ∈ Ici 2)).mp
    rw [hr]
    norm_num [separationCubic]

/-- The strict six-decimal rounding interval of the J* gap in `rem:finite`. -/
theorem jStar_gap_rounding :
    5938735 / 10000000 < graphPositiveEnergy jStar - 10 ∧
    graphPositiveEnergy jStar - 10 < 5938745 / 10000000 := by
  obtain ⟨c, hc, hr, hgap⟩ := jStar_gap_eq
  obtain ⟨hl, hu⟩ := separationCubic_positive_enclosure hc.1 hr
  rw [hgap]
  have h5 : 2236067977 / 1000000000 < √5 ∧ √5 < 2236067978 / 1000000000 := by
    exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have h13 : 3605551275 / 1000000000 < √13 ∧ √13 < 3605551276 / 1000000000 := by
    exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  constructor
  · have hs := pow_lt_pow_left₀ hu (by linarith [hc.1]) (by decide : 2 ≠ 0)
    linarith [h5.2, h13.1]
  · have hs := pow_lt_pow_left₀ hl (by norm_num) (by decide : 2 ≠ 0)
    linarith [h5.1, h13.2]

end PositiveSquareEnergy
