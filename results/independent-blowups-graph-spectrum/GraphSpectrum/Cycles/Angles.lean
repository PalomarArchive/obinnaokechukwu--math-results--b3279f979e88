module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Fourier angles of odd cycles

In §6.1 the eigenvalues of the cycle Gram matrix are
`1 + cos (2πk/r) / c`, where `c = cos (π/r)`. We bound their numerators
after multiplying by the positive factor `c`.
-/

namespace GraphSpectrum.Cycles

theorem angle_bounds {r : ℕ} (hr : 5 ≤ r) :
    0 < Real.cos (Real.pi / r) ∧ Real.cos (Real.pi / r) < 1 := by
  have hr' : (2 : ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  have hpos : 0 < Real.pi / r := by positivity
  have hlt : Real.pi / r < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hr'
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hpos, hlt⟩, ?_⟩
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hlt.le hpos

theorem frequency_nonneg {r : ℕ} [NeZero r] (ho : Odd r) (hr : 5 ≤ r) (k : ZMod r) :
    0 ≤ Real.cos (Real.pi / r) + (ZMod.stdAddChar k).re := by
  have half (j : ZMod r) (hj : 2 * j.val + 1 ≤ r) :
      0 ≤ Real.cos (Real.pi / r) + (ZMod.stdAddChar j).re := by
    have hangle : 2 * Real.pi * (j.val / (r : ℝ)) ≤ Real.pi - Real.pi / r := by
      have hj' : 2 * (j.val : ℝ) + 1 ≤ r := by exact_mod_cast hj
      rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul,
      Complex.mul_I_im, Complex.ofReal_re, ← neg_le_iff_add_nonneg', ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (sub_le_self _ (by positivity)) hangle
  by_cases hk : 2 * k.val + 1 ≤ r
  · exact half k hk
  -- Reflection preserves the real part and puts the frequency in the first semicircle.
  have hneg : 2 * (-k).val + 1 ≤ r := by
    obtain ⟨m, hm⟩ := ho
    rw [ZMod.neg_val]
    split <;> omega
  simpa only [AddChar.map_neg_eq_conj, Complex.conj_re] using half (-k) hneg

end GraphSpectrum.Cycles
