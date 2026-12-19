module

public import GraphSpectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Loss in the pointwise comparison

For Proposition 7.2, evaluate the loss at the upper bound ℓ K on local mass.
The first factor has logarithm tending to zero, and the tag term is bounded
by 2 raised to the power −√ℓ.
-/

open Filter Topology

namespace GraphSpectrum

private theorem tendsto_sqrt_natCast :
    Tendsto (fun l : ℕ => Real.sqrt l) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_loss_parameter :
    Tendsto (fun l : ℕ => 1 + 1 / Real.sqrt l) atTop (𝓝 1) := by
  simpa only [add_zero] using
    (tendsto_sqrt_natCast.const_div_atTop 1).const_add 1

private theorem tendsto_mass_factor {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (fun l : ℕ => ((l : ℝ) * K) ^ (1 - 1 / (1 + 1 / Real.sqrt l)))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun l : ℕ => Real.log l / Real.sqrt l) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def, Pi.div_apply] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hscale := (hlog.add (tendsto_sqrt_natCast.const_div_atTop (Real.log K))).div
    tendsto_loss_parameter one_ne_zero
  have hexp := hscale.rexp
  rw [add_zero, zero_div, Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hp : 1 + 1 / Real.sqrt l ≠ 0 := by positivity
  rw [Real.rpow_def_of_pos (mul_pos hl' hK'), Real.log_mul hl'.ne' hK'.ne',
    one_sub_div hp, add_sub_cancel_left]
  congr 1
  simp only [Pi.div_apply]
  ring

private theorem tendsto_tag_power :
    Tendsto (fun l : ℕ => ((l * 2 ^ l : ℕ) : ℝ) ^ (1 - (1 + 1 / Real.sqrt l)))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun l : ℕ => (2 : ℝ) ^ (-Real.sqrt l)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (tendsto_neg_atTop_atBot.comp tendsto_sqrt_natCast)
  refine tendsto_const_nhds.squeeze' hupper (.of_forall fun l => ?_) ?_
  · exact Real.rpow_nonneg (by positivity) _
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_add_cancel_left]
  calc
    _ ≤ ((2 : ℝ) ^ l) ^ (-(1 / Real.sqrt l)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hl)) (by simp)
    _ = 2 ^ (-Real.sqrt l) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_neg, ← mul_div_assoc, mul_one, Real.div_sqrt]

/-- At the mass bound ℓ K the loss for m = ℓ 2^ℓ and p = 1 + 1/√ℓ tends to one. -/
theorem tendsto_pointwise_loss {K : ℝ} (hK : 1 ≤ K) (d : ℕ) :
    Tendsto (fun l : ℕ => loss ((l : ℝ) * K) d (l * 2 ^ l) (1 + 1 / Real.sqrt l))
      atTop (𝓝 1) := by
  have hbase := (tendsto_tag_power.const_mul (d : ℝ)).const_add 1
  rw [mul_zero, add_zero] at hbase
  have hinv := tendsto_const_nhds.div tendsto_loss_parameter one_ne_zero (a := (1 : ℝ))
  simpa only [loss, Pi.div_apply, Real.one_rpow, mul_one] using
    (tendsto_mass_factor hK).mul (hbase.rpow hinv (.inl one_ne_zero))

end GraphSpectrum
