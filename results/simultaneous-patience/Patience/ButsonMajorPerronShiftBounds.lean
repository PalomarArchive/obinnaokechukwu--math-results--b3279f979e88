module
public import Patience.ButsonMinorPointScalingModel

/-! # Real bounds on the shifted saddle rectangle

Drappeau–Shao, Proposition 4.5, around (4.20): on the interval
from the anchor saddle to the earlier cutoff saddle, the true
Rankin numerator does not increase, and the variance is bounded
below by the variance at the earlier cutoff saddle.
-/

@[expose] public section
namespace Patience.Sharp
open Set Real Filter
noncomputable section

/-- The actual saddle variance is antitone on positive real parts. -/
theorem friableSaddleVariance_antitone (y : ℝ) :
    AntitoneOn (friableSaddleVariance y) (Ioi 0) := by
  intro s hs t ht hst
  unfold friableSaddleVariance
  apply Finset.sum_le_sum
  intro p hp
  have hp₁ : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hS : 0<(p:ℝ)^s-1 := sub_pos.mpr (one_lt_rpow hp₁ hs)
  have hT : 0<(p:ℝ)^t-1 := sub_pos.mpr (one_lt_rpow hp₁ ht)
  have hn : (p:ℝ)^s-1≤(p:ℝ)^t-1 :=
    sub_le_sub_right (rpow_le_rpow_of_exponent_le hp₁.le hst) _
  have hInv := inv_anti₀ hS hn
  have he (r : ℝ) (hr : 0<(p:ℝ)^r-1) :
      (log (p:ℝ))^2*(p:ℝ)^r/((p:ℝ)^r-1)^2 =
        (log (p:ℝ))^2*(((p:ℝ)^r-1)⁻¹+(((p:ℝ)^r-1)⁻¹)^2) := by
    field_simp
    ring
  rw [he t hT,he s hS]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hInv (pow_le_pow_left₀ (inv_nonneg.mpr hT.le) hInv 2)) (sq_nonneg _)

/-- The actual Rankin numerator is antitone up to its minimizing
positive saddle. -/
theorem friableSaddleNumerator_antitone_to_saddle {x y a : ℝ}
    (hx : 1<x) (hy : 2≤y) (ha : 0<a) :
    AntitoneOn (fun s : ℝ => x^s*friableRealZeta y s) (Icc a (smoothSaddle x y)) := by
  let f := friableLogSaddleNumerator x y
  let b := smoothSaddle x y
  obtain ⟨hb,hE⟩ := smoothSaddle_spec hx hy
  have hδ (s : ℝ) (hs : 0<s) : HasDerivAt f (log x-saddlePrimeSum y s) s :=
    hasDerivAt_friableLogSaddleNumerator x y hs
  have hh : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro s hs
      exact (hδ _ (ha.trans_le hs.1)).continuousAt.continuousWithinAt
    · intro s hs
      exact (hδ _ (ha.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hm := interior_subset hs
      have hs₀ : 0<s := ha.trans_le hm.1
      rw [(hδ _ hs₀).deriv,← hE]
      exact sub_nonpos.mpr ((saddlePrimeSum_strictAntiOn hy).antitoneOn hs₀ hb hm.2)
  intro s hs t ht hst
  have hs₀ : 0<s := ha.trans_le hs.1
  have ht₀ : 0<t := ha.trans_le ht.1
  have hX := zero_lt_one.trans hx
  have hlog (r : ℝ) (hr : 0<r) : log (x^r*friableRealZeta y r) = f r := by
    rw [log_mul (rpow_pos_of_pos hX _).ne' (friableRealZeta_pos _ hr).ne',
      log_rpow hX]
    rfl
  have h := hh hs ht hst
  rw [← hlog t ht₀,← hlog s hs₀] at h
  exact (log_le_log_iff (mul_pos (rpow_pos_of_pos hX _) (friableRealZeta_pos _ ht₀))
    (mul_pos (rpow_pos_of_pos hX _) (friableRealZeta_pos _ hs₀))).mp h

end
end Patience.Sharp
