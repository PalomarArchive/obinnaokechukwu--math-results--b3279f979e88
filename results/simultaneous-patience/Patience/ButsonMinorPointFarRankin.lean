module
public import Patience.ButsonMinorPointScaleMonotone

/-! # dBT §5.2 one-sided suppression at far smaller count scales

The source compares logarithmic saddle numerators and gains a
nonnegative integral in its exponent. For a fixed fractional-log
separation, a short right displacement of the actual saddle gives
a direct one-sided version sufficient for a Rankin upper bound.
No actual saddle count approximation is assumed in these lemmas. -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

/-- Actual saddle sum cannot decrease faster than its bounded
variance to the right of its root. -/
theorem minorSaddleSum_right_lower {Y y a s : ℝ}
    (hY : 1<Y) (hy : 2≤y) (ha : 0<a) (haα : a≤smoothSaddle Y y)
    (hs : smoothSaddle Y y≤s) :
    log Y - ((1-(2:ℝ)^(-a))⁻¹*log y*log Y)*(s-smoothSaddle Y y) ≤
      saddlePrimeSum y s := by
  let α := smoothSaddle Y y
  let C := (1-(2:ℝ)^(-a))⁻¹
  let M := C*log y*log Y
  let f (t : ℝ) := saddlePrimeSum y t+M*t
  have ha0 : 0<α := ha.trans_le haα
  have hlog : 0≤log y := log_nonneg (by linarith)
  have hC : 0≤C := inv_nonneg.mpr (sub_nonneg.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)).le)
  have hroot := (smoothSaddle_spec hY hy).2
  have hd (t : ℝ) (ht : 0<t) : HasDerivAt f (M-friableSaddleVariance y t) t := by
    change HasDerivAt (saddlePrimeSum y + fun t : ℝ => M*t)
      (M-friableSaddleVariance y t) t
    simpa only [id_eq,mul_one,sub_eq_add_neg,add_comm] using
      ((hasDerivAt_saddlePrimeSum y ht).add ((hasDerivAt_id t).const_mul M))
  have hm : MonotoneOn f (Icc α s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hd t (ha0.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (ha0.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hj := (interior_subset ht).1
      have ht0 := ha0.trans_le hj
      rw [(hd t ht0).deriv]
      apply sub_nonneg.mpr
      have hp := (saddlePrimeSum_strictAntiOn hy).antitoneOn ha0 ht0 hj
      rw [hroot] at hp
      exact (friableSaddleVariance_le hy ha (haα.trans hj)).trans
        (mul_le_mul_of_nonneg_left hp (mul_nonneg hC hlog))
  have hh := hm ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs
  change saddlePrimeSum y α+M*α≤saddlePrimeSum y s+M*s at hh
  change saddlePrimeSum y α=log Y at hroot
  rw [hroot] at hh
  change log Y-M*(s-α)≤saddlePrimeSum y s
  linarith

/-- If t≤Y^η, right displacement by the source variance scale
gives a genuine exponential saving on the actual Rankin numerator. -/
theorem minorFarRankin_log_saving {t Y y a η : ℝ}
    (ht : 0<t) (hY : 1<Y) (hy : 2≤y) (ha : 0<a)
    (haα : a≤smoothSaddle Y y) (hη : η<1) (htY : t≤Y^η) :
    let α := smoothSaddle Y y
    let C := (1-(2:ℝ)^(-a))⁻¹
    let ρ := (1-η)/(2*C*log y)
    friableLogSaddleNumerator t y (α+ρ) ≤
      friableLogSaddleNumerator t y α - ((1-η)/2*log Y)*ρ := by
  dsimp only
  let α := smoothSaddle Y y
  let C := (1-(2:ℝ)^(-a))⁻¹
  let ρ := (1-η)/(2*C*log y)
  let M := C*log y*log Y
  let K := (1-η)/2*log Y
  let f (s : ℝ) := friableLogSaddleNumerator t y s + K*s
  have hY0 := zero_lt_one.trans hY
  have ha0 : 0<α := ha.trans_le haα
  have hC : 0<C := inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)))
  have hLy : 0<log y := log_pos (by linarith)
  have hLY : 0<log Y := log_pos hY
  have hρ : 0<ρ := div_pos (sub_pos.mpr hη) (by positivity)
  have hM : 0≤M := by dsimp [M]; positivity
  have hlogt : log t≤η*log Y := by
    have h := log_le_log ht htY
    rwa [log_rpow hY0] at h
  have he : M*ρ = K := by dsimp [M,ρ,K]; field_simp
  have hd (s : ℝ) (hs : 0<s) :
      HasDerivAt f (log t-saddlePrimeSum y s+K) s := by
    change HasDerivAt (friableLogSaddleNumerator t y + fun u : ℝ => K*u)
      (log t-saddlePrimeSum y s+K) s
    simpa only [id_eq,mul_one] using
      ((hasDerivAt_friableLogSaddleNumerator t y hs).add ((hasDerivAt_id s).const_mul K))
  have hA : AntitoneOn f (Icc α (α+ρ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro s hs
      exact (hd s (ha0.trans_le hs.1)).continuousAt.continuousWithinAt
    · intro s hs
      exact (hd s (ha0.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨hl,hu⟩ := interior_subset hs
      rw [(hd s (ha0.trans_le hl)).deriv]
      have hS := minorSaddleSum_right_lower hY hy ha haα hl
      change log Y-M*(s-α)≤saddlePrimeSum y s at hS
      have hρ' : M*(s-α)≤K :=
        (mul_le_mul_of_nonneg_left (by linarith only [hu] : s-α≤ρ) hM).trans_eq he
      dsimp [K] at hρ' ⊢
      nlinarith only [hS,hρ',hlogt]
  have hh : α≤α+ρ := by linarith
  have h := hA ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh
  change friableLogSaddleNumerator t y (α+ρ)+K*(α+ρ) ≤
    friableLogSaddleNumerator t y α+K*α at h
  change friableLogSaddleNumerator t y (α+ρ) ≤ friableLogSaddleNumerator t y α-K*ρ
  linarith

/-- The actual far small smooth count carries the exponential
discount before the Gaussian normalization. -/
theorem minorFarRankin_count_saving {t Y y a η : ℝ}
    (ht : 0<t) (hY : 1<Y) (hy : 2≤y) (ha : 0<a)
    (haα : a≤smoothSaddle Y y) (hη : η<1) (htY : t≤Y^η) :
    let α := smoothSaddle Y y
    let C := (1-(2:ℝ)^(-a))⁻¹
    let ρ := (1-η)/(2*C*log y)
    friableCountReal t y ≤
      (t^α*friableRealZeta y α)*exp (-(((1-η)/2*log Y)*ρ)) := by
  dsimp only
  let α := smoothSaddle Y y
  let C := (1-(2:ℝ)^(-a))⁻¹
  let ρ := (1-η)/(2*C*log y)
  let K := (1-η)/2*log Y
  have ha0 : 0<α := ha.trans_le haα
  have hC : 0<C := inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)))
  have hLy : 0<log y := log_pos (by linarith)
  have hρ : 0<ρ := div_pos (sub_pos.mpr hη) (by positivity)
  have hs : 0<α+ρ := by positivity
  have hlog (s : ℝ) (hs : 0<s) :
      exp (friableLogSaddleNumerator t y s)=t^s*friableRealZeta y s := by
    unfold friableLogSaddleNumerator
    rw [exp_add,exp_log (friableRealZeta_pos y hs),rpow_def_of_pos ht,mul_comm s]
  have hh := exp_le_exp.mpr (minorFarRankin_log_saving ht hY hy ha haα hη htY)
  change exp (friableLogSaddleNumerator t y (α+ρ)) ≤
    exp (friableLogSaddleNumerator t y α-K*ρ) at hh
  rw [hlog _ hs,sub_eq_add_neg,exp_add,hlog _ ha0] at hh
  exact (friableCountReal_le_rankin ht hs).trans hh

end
end Patience.Sharp
