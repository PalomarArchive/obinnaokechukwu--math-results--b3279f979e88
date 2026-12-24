module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Fixed-polylog size comparison for the short positive shift

At H=2001 take T=(log N)^16012. For u≥y^(1/100),
κ≥2400·32030 ensures u^(1/24)≥T²(log N)^6. Thus the
crude positive left-side loss u^(11/12) T² has ample room.
This is parameter arithmetic, not a quantitative prime estimate. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

theorem smoothHarper_short_positive_cutoff_absorbs_left {κ : ℕ} (hκ : 2400*32030≤κ)
    {L u ε : ℝ} (hL : 1≤L) (hu : (L^κ)^((1/100):ℝ)≤u)
    (hε : (9/10:ℝ)*ε≤1/24) :
    u^((11/12):ℝ)*(L^16012)^2*L^6≤u^(1-(9/10:ℝ)*ε) := by
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hY : 1≤L^κ := one_le_pow₀ hL
  have hu₁ : 1≤u := (one_le_rpow hY (by norm_num)).trans hu
  have hu₀ : 0<u := zero_lt_one.trans_le hu₁
  have hE : (32030:ℝ)≤(κ:ℝ)/2400 := by
    have H : (2400*32030:ℝ)≤κ := by exact_mod_cast hκ
    linarith
  have hU : L^32030≤u^((1/24):ℝ) := by
    calc
      _ ≤ L^((κ:ℝ)/2400) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hL hE
      _ = ((L^κ)^((1/100):ℝ))^((1/24):ℝ) := by
        rw [← rpow_natCast,← rpow_mul (by positivity : (0:ℝ)≤L^((κ:ℝ))),
          ← rpow_mul hL₀.le]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow (by positivity) hu (by norm_num)
  calc
    _ = u^((11/12):ℝ)*L^32030 := by
      rw [← pow_mul,mul_assoc,← pow_add]
    _ ≤ u^((11/12):ℝ)*u^((1/24):ℝ) :=
      mul_le_mul_of_nonneg_left hU (rpow_nonneg hu₀.le _)
    _ = u^((23/24):ℝ) := by rw [← rpow_add hu₀]; norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le hu₁ (by linarith)

end
end Patience.Sharp
