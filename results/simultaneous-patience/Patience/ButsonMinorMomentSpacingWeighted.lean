module
public import Patience.ButsonMinorMomentDivisorPower

/-! The low-divisor/high-divisor split in Bourgain's Fourier spacing
argument. The zero mode is handled separately, not absorbed into an
arbitrary frequency range. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem split_power_majorant {a H : ℝ} (ha : 0≤a) (hH : 0<H) (b : ℕ) :
    a ≤ H + a^(b+1)/H^b := by
  by_cases h : a≤H
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hh : H^b≤a^b := pow_le_pow_left₀ hH.le (le_of_not_ge h) _
    have ht : a≤a^(b+1)/H^b := by
      apply (le_div_iff₀ (pow_pos hH _)).2
      rw [pow_succ, mul_comm (a^b)]
      exact mul_le_mul_of_nonneg_left hh ha
    exact ht.trans (le_add_of_nonneg_left hH.le)

/-- The divisor-weighted positive frequency sum splits into a small
divisor factor times the spectral energy and a tunably small error
times the trivial highest weight. -/
theorem momentDivisors_weighted_positive_bound {σ A : ℝ} (hσ : 0<σ) :
    ∃ K : ℝ, 0<K ∧ ∀ (Q Y : ℕ), 0<Q →
      ∀ (w : ℕ → ℝ) (W : ℝ), (∀ n∈Icc 1 Y, 0≤w n ∧ w n≤W) →
      (∑ n∈Icc 1 Y, (momentDivisors Q n).card*w n) ≤
        (Q:ℝ)^σ*(∑ n∈Icc 1 Y, w n) + K*Y*W*(Q:ℝ)^(-A) := by
  let b := ⌈(A+σ)/σ⌉₊
  have hb : A+σ≤σ*(b:ℝ) := by
    have h := (Nat.le_ceil ((A+σ)/σ))
    nlinarith [(div_le_iff₀ hσ).1 h]
  obtain ⟨K,hK,h⟩ := momentDivisors_power_bound (show 0<b+1 by omega) hσ
  refine ⟨K,hK,?_⟩
  intro Q Y hQ w W hw
  let H := (Q:ℝ)^σ
  have hQc : (0:ℝ)<Q := by exact_mod_cast hQ
  have hH : 0<H := Real.rpow_pos_of_pos hQc _
  have hb0 : 0<H^b := pow_pos hH _
  by_cases hY : 0<Y
  · have hW : 0≤W := ((hw 1 (mem_Icc.mpr ⟨le_rfl,hY⟩)).1).trans
      (hw 1 (mem_Icc.mpr ⟨le_rfl,hY⟩)).2
    have hscale : H/H^b ≤ (Q:ℝ)^(-A) := by
      dsimp [H]
      rw [←Real.rpow_natCast,←Real.rpow_mul hQc.le,←Real.rpow_sub hQc]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ) (by linarith)
    calc
      _ ≤ ∑ n∈Icc 1 Y, (H*w n + W/H^b*((momentDivisors Q n).card:ℝ)^(b+1)) := by
        refine sum_le_sum (fun n hn => ?_)
        let d : ℝ := (momentDivisors Q n).card
        have hd : 0≤d := Nat.cast_nonneg _
        calc
          _ ≤ (H+d^(b+1)/H^b)*w n :=
            mul_le_mul_of_nonneg_right (split_power_majorant hd hH b) (hw n hn).1
          _ = H*w n + w n/H^b*d^(b+1) := by ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hw n hn).2 hb0.le) (pow_nonneg hd (b+1)))
      _ = H*(∑ n∈Icc 1 Y,w n) + W/H^b*(∑ n∈Icc 1 Y,((momentDivisors Q n).card:ℝ)^(b+1)) := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum]
      _ ≤ H*(∑ n∈Icc 1 Y,w n) + W/H^b*(K*Y*H) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h Q Y hQ) (show 0≤W/H^b by positivity))
      _ = H*(∑ n∈Icc 1 Y,w n) + (K*Y*W)*(H/H^b) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (show 0≤K*(Y:ℝ)*W by positivity))
  · have hz : Y=0 := by omega
    simp [hz]

end
end Patience.Sharp
