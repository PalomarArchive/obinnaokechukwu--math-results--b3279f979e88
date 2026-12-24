module
public import Patience.ButsonLocalWave

/-! # Exact cutoff branches and degree-one A.4 wave bound

Writing t = p^(-α), the primitive wave at p^(m+1) for p≤y is
t^m[t − (1−t)/(p−1)]. For p>y only the prime
conductor survives, with wave −1/(p−1). -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

theorem localSmoothWave_primitive_small {p : ℕ} (hp : p.Prime) (m : ℕ)
    (α : ℝ) {y : ℝ} (hy : (p:ℝ)≤y) (a : ZMod (p^(m+1))) [NeZero (p^(m+1))]
    (ha : ¬ p ∣ a.val) :
    localSmoothWave p (m+1) α y a =
      Complex.ofReal ((p:ℝ)^(-α*(m:ℝ)) *
        ((p:ℝ)^(-α) - (1-(p:ℝ)^(-α))/((p:ℝ)-1))) := by
  rw [localSmoothWave_primitive_weight_sub hp m α y a ha, ← Complex.ofReal_sub]
  congr 1
  simp only [localSmoothWeight,localExponent_zero hp,lt_irrefl,ite_false,
    localPenultimateWeight,not_lt_of_ge hy,
    Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  rw [Nat.cast_add,Nat.cast_one, mul_add, mul_one, rpow_add hp0]
  have hpow : (p:ℝ)^((1-α)*(m:ℝ)) = (p:ℝ)^m * (p:ℝ)^(-α*(m:ℝ)) := by
    rw [show (1-α)*(m:ℝ)=(m:ℝ)+(-α)*(m:ℝ) by ring,rpow_add hp0,rpow_natCast]
  rw [hpow]
  have hpw : (p:ℝ)^m ≠ 0 := pow_ne_zero _ hp0.ne'
  field_simp [hpw,(ne_of_gt (sub_pos.mpr hp1))]

theorem localSmoothWave_primitive_large {p : ℕ} (hp : p.Prime) (m : ℕ)
    (α : ℝ) {y : ℝ} (hy : y<(p:ℝ)) (a : ZMod (p^(m+1))) [NeZero (p^(m+1))]
    (ha : ¬ p ∣ a.val) :
    localSmoothWave p (m+1) α y a =
      if m=0 then -((p:ℂ)-1)⁻¹ else 0 := by
  rw [localSmoothWave_primitive_weight_sub hp m α y a ha]
  simp only [localSmoothWeight,localExponent_zero hp,Nat.add_one_ne_zero,ite_false,ite_eq_left hy,
    localPenultimateWeight,Complex.ofReal_zero,zero_sub]
  split_ifs with hm
  · simp [hm,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le]
  · simp

/-- Exact A.4 prime-power majorant, with absolute constant 2 and no
analytic estimate beyond the degree-one complete-sum cancellation. -/
theorem localSmoothWave_primitive_norm_le {p : ℕ} (hp : p.Prime) (m : ℕ)
    {α : ℝ} (hα : 0<α) (hα' : α≤1) (y : ℝ) (a : ZMod (p^(m+1)))
    [NeZero (p^(m+1))] (ha : ¬ p ∣ a.val) :
    ‖localSmoothWave p (m+1) α y a‖ ≤ 2*(p:ℝ)^(-α*((m+1:ℕ):ℝ)) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  let t := (p:ℝ)^(-α)
  have ht0 : 0<t := rpow_pos_of_pos hp0 _
  have ht1 : t≤1 := rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.mpr hα.le)
  have hti : (p:ℝ)⁻¹ ≤ t := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hdn : 0 < (p:ℝ)-1 := sub_pos.mpr hp1
  by_cases hy : (p:ℝ)≤y
  · rw [localSmoothWave_primitive_small hp m α hy a ha, Complex.norm_real, Real.norm_eq_abs]
    change |(p:ℝ)^(-α*(m:ℝ)) * (t-(1-t)/((p:ℝ)-1))| ≤ _
    have h1 : 0 ≤ (1-t)/((p:ℝ)-1) := div_nonneg (sub_nonneg.mpr ht1) hdn.le
    have h2 : (1-t)/((p:ℝ)-1) ≤ t := by
      apply (div_le_iff₀ hdn).2
      have hi : 1 ≤ t*(p:ℝ) := by
        exact (div_le_iff₀ hp0).mp (by simpa only [one_div] using hti)
      nlinarith only [hi]
    rw [abs_of_nonneg (mul_nonneg (rpow_nonneg hp0.le _) (sub_nonneg.mpr h2))]
    calc
      _ ≤ (p:ℝ)^(-α*(m:ℝ))*t :=
        mul_le_mul_of_nonneg_left (sub_le_self _ h1) (rpow_nonneg hp0.le _)
      _ = (p:ℝ)^(-α*((m+1:ℕ):ℝ)) := by
        dsimp [t]
        rw [← rpow_add hp0]
        congr 1
        push_cast
        ring
      _ ≤ _ := by linarith only [rpow_nonneg hp0.le (-α*((m+1:ℕ):ℝ))]
  · rw [localSmoothWave_primitive_large hp m α (not_le.mp hy) a ha]
    split_ifs with hm
    · subst m
      simp only [zero_add,Nat.cast_one,mul_one,norm_neg,norm_inv]
      have hn : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
        rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdn]
      rw [hn]
      calc
        ((p:ℝ)-1)⁻¹ ≤ 2 * (p:ℝ)⁻¹ := by
          rw [← div_eq_mul_inv,inv_eq_one_div]
          exact (div_le_div_iff₀ hdn hp0).2 (by linarith)
        _ ≤ 2*t := mul_le_mul_of_nonneg_left hti (by norm_num)
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) (rpow_nonneg hp0.le _)

end
end Patience.Sharp
