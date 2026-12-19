module

public import GraphSpectrum.Duality
public import GraphSpectrum.Rate.Rounding

@[expose] public section

/-!
# Zero-error simulation with a noiseless side message

Proposition 7.1. A maximizing spectral point bounds the required number
of labels from below. A single catalyst gives an upper bound with only
logarithmic overhead per block.
-/

open Filter Topology

namespace GraphSpectrum

private theorem logb_rho_le_blockRate {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V)
    {n : ℕ} (hn : 0 < n) (hc : sideCount X Y n ∈ admissibleCounts X Y n) :
    Real.logb 2 (max 1 (rho X Y)) ≤ blockRate X Y n := by
  have hpow : max 1 (rho X Y) ^ n ≤ (sideCount X Y n : ℝ) := by
    rcases le_total (rho X Y) 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact Nat.one_le_cast.2 hc.1
    · obtain ⟨f, hf, heq⟩ := (rho_isGreatest hX hY).1
      have hs : IsSpectral f := hf
      change f X / f Y = rho X Y at heq
      rw [max_eq_right h, ← heq, div_pow, div_le_iff₀ (pow_pos (hs.pos hY) n)]
      have hm := hs.mono hc.2
      rw [hs.power, hs.copies, hs.power] at hm
      exact hm
  rw [blockRate, le_div_iff₀ (Nat.cast_pos.2 hn), mul_comm, ← Real.logb_pow]
  exact Real.logb_le_logb_of_le one_lt_two (pow_pos (lt_max_of_lt_left zero_lt_one) n) hpow

private theorem tendsto_logb_linear_pow {C u : ℝ} (hC : 0 < C) (hu : 0 < u) :
    Tendsto (fun n : ℕ => Real.logb 2 (C * n * u ^ n) / n)
      atTop (𝓝 (Real.logb 2 u)) := by
  have hconst : Tendsto (fun n : ℕ => Real.logb 2 C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) := by
    simp_rw [Real.logb, div_right_comm _ (Real.log 2)]
    simpa only [Function.comp_def, id_eq, zero_div] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).div_const (Real.log 2)
  have hsum := (hconst.add hlog).add_const (Real.logb 2 u)
  rw [zero_add, zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  rw [Real.logb_mul (mul_pos hC hnr).ne' (pow_pos hu n).ne', Real.logb_mul hC.ne' hnr.ne',
    Real.logb_pow, add_div, add_div, mul_div_cancel_left₀ _ hnr.ne']

private theorem blockRate_eventually_lt {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V)
    {t : ℝ} (ht : Real.logb 2 (max 1 (rho X Y)) < t) :
    ∀ᶠ n in atTop, blockRate X Y n < t := by
  obtain ⟨h₁, hρ⟩ := max_lt_iff.1
    ((Real.logb_lt_iff_lt_rpow one_lt_two (lt_max_of_lt_left zero_lt_one)).1 ht)
  rw [rho_eq_sInf hX hY] at hρ
  obtain ⟨_, ⟨a, b, Z, ha, hb, hZ, h, rfl⟩, hab⟩ :=
    exists_lt_of_csInf_lt (catalystRatios_nonempty hX hY) hρ
  let u := max 1 ((a : ℝ) / b)
  let C := (Z.card : ℝ) * (1 + a)
  have hu : 0 < u := lt_max_of_lt_left zero_lt_one
  have hlt : Real.logb 2 u < t :=
    (Real.logb_lt_iff_lt_rpow one_lt_two hu).2 (max_lt_iff.2 ⟨h₁, hab⟩)
  have hcard : 0 < (Z.card : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hZ)
  have hC : 0 < C := mul_pos hcard (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _))
  have hlim := tendsto_logb_linear_pow hC hu
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hlt)] with n hn hnt
  have hna : 1 + (n : ℝ) * a ≤ (1 + (a : ℝ)) * n := by
    rw [add_mul, one_mul, mul_comm (a : ℝ)]
    exact add_le_add (Nat.one_le_cast.2 hn) le_rfl
  have hcount : (sideCount X Y n : ℝ) ≤ C * n * u ^ n := by
    refine (sideCount_le_catalyst ha hb hZ h n).trans ?_
    unfold C
    rw [mul_assoc _ _ (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna hcard.le) (pow_pos hu n).le
  have hc : 0 < (sideCount X Y n : ℝ) := Nat.cast_pos.2 (sideCount_isLeast hX hY n).1.1
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le one_lt_two hc hcount) (Nat.cast_nonneg n)) hnt

/-- Proposition 7.1, including existence of the least positive count at every length. -/
theorem simulation_rate {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V) :
    (∀ n, IsLeast (admissibleCounts X Y n) (sideCount X Y n)) ∧
    Tendsto (blockRate X Y) atTop (𝓝 (rate X Y)) ∧
    rate X Y = Real.logb 2 (max 1 (rho X Y)) := by
  have hlim : Tendsto (blockRate X Y) atTop (𝓝 (Real.logb 2 (max 1 (rho X Y)))) := by
    refine tendsto_order.2 ⟨?_, fun _ ht =>
      blockRate_eventually_lt hX hY ht⟩
    intro t ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ht.trans_le (logb_rho_le_blockRate hX hY hn (sideCount_isLeast hX hY n).1)
  have heq : rate X Y = Real.logb 2 (max 1 (rho X Y)) := hlim.limUnder_eq
  exact ⟨sideCount_isLeast hX hY, heq.symm ▸ hlim, heq⟩

end GraphSpectrum
