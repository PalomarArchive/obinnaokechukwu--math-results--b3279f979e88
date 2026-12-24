module
public import Patience.ButsonAnalyticSaddle
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Fixed-exponent prime-sum comparison and the compact saddle range

A restricted bracketing comparison along the source's partial-summation
route. The already proved Chebyshev bounds suffice here; the full
quantitative Hildebrand–Tenenbaum estimate is not asserted. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set Finset MeasureTheory
open scoped Topology Interval Chebyshev
noncomputable section

theorem saddle_theta_eq (y : ℝ) :
    θ y = ∑ p ∈ saddlePrimes y, log (p:ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  rfl

/-- The weighted prime sum, via exactly the Abel summation step. -/
theorem saddleWeightedPrimeSum_partialSummation {a y : ℝ} (hy : 2≤y) :
    (∑ p ∈ saddlePrimes y, (p:ℝ)^(-a)*log (p:ℝ)) =
      y^(-a)*θ y + ∫ t : ℝ in (2:ℝ)..y, (a*t^(-a-1))*θ t := by
  let c : ℕ → ℝ := (Set.ofPred Nat.Prime).indicator (fun p : ℕ => log (p:ℝ))
  let f : ℝ → ℝ := fun t => t^(-a)
  have hc₀ : c 0=0 := by simp [c]
  have hc₁ : c 1=0 := by simp [c]
  have hc (z : ℝ) : ∑ p ∈ Finset.Icc 0 ⌊z⌋₊, c p = θ z := by
    rw [Chebyshev.theta_eq_sum_Icc,Finset.sum_filter]
    simp [c,Set.indicator_apply]
  have hf (x : ℝ) (hx : x ∈ Icc (2:ℝ) y) :
      HasDerivAt f ((-a)*x^(-a-1)) x :=
    Real.hasDerivAt_rpow_const (.inl (by linarith [hx.1]))
  have hg : ContinuousOn (fun t : ℝ => (-a)*t^(-a-1)) (Icc (2:ℝ) y) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => .inl (by change t≠0; linarith [ht.1]))
  have hInt : IntegrableOn (deriv f) (Icc (2:ℝ) y) := by
    apply hg.integrableOn_Icc.congr_fun _ measurableSet_Icc
    exact fun t ht => (hf t ht).deriv.symm
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (f:=f) hc₀ hc₁ y
    (fun t ht => (hf t ht).differentiableAt) hInt
  simp_rw [hc,← intervalIntegral.integral_of_le hy] at hAbel
  have hsum : (∑ p ∈ Finset.Icc 0 ⌊y⌋₊, f p*c p) =
      ∑ p ∈ saddlePrimes y, (p:ℝ)^(-a)*log (p:ℝ) := by
    unfold saddlePrimes
    rw [Nat.range_succ_eq_Icc_zero,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [f,c,hp]
  rw [hsum] at hAbel
  rw [hAbel]
  change f y * θ y - (∫ t in (2:ℝ)..y, deriv f t*θ t) = _
  have he : (∫ t in (2:ℝ)..y, deriv f t*θ t) =
      -(∫ t in (2:ℝ)..y, (a*t^(-a-1))*θ t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy] at ht
    change deriv f t*θ t = -(a*t^(-a-1)*θ t)
    rw [(hf t ht).deriv]
    ring
  rw [he,sub_neg_eq_add]

theorem saddleWeightedPrimeSum_upper {a y : ℝ} (ha : 0<a) (ha1 : a<1) (hy : 2≤y) :
    (∑ p ∈ saddlePrimes y, (p:ℝ)^(-a)*log (p:ℝ)) ≤
      (log 4/(1-a))*y^(1-a) := by
  have hy0 : 0<y := by linarith
  have hd : 0<1-a := sub_pos.mpr ha1
  have h4 : 0<log (4:ℝ) := log_pos (by norm_num)
  have hct : ContinuousOn (fun t : ℝ => a*t^(-a-1)) [[(2:ℝ),y]] := by
    rw [uIcc_of_le hy]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => .inl (by change t≠0; linarith [ht.1]))
  have hi₁ : IntervalIntegrable (fun t : ℝ => (a*t^(-a-1))*θ t) volume 2 y :=
    Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul hct
  have hi₂ : IntervalIntegrable (fun t : ℝ => a*log 4*t^(-a)) volume 2 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -a)).const_mul _
  have hI := intervalIntegral.integral_mono_on hy hi₁ hi₂ (by
    intro t ht
    have htp : 0<t := by linarith [ht.1]
    calc
      _ ≤ (a*t^(-a-1))*(log 4*t) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x htp.le) (by positivity)
      _ = _ := by
        have h := Real.rpow_add_one htp.ne' (-a-1)
        rw [show -a-1+1= -a by ring] at h
        nlinarith only [congrArg (fun z : ℝ => a*log 4*z) h])
  rw [intervalIntegral.integral_const_mul,integral_rpow (.inl (by linarith : -1 < -a)),
    show -a+1=1-a by ring] at hI
  have hY : y^(-a)*θ y ≤ log 4*y^(1-a) := by
    calc
      _ ≤ y^(-a)*(log 4*y) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hy0.le) (by positivity)
      _ = _ := by
        have h := Real.rpow_add_one hy0.ne' (-a)
        rw [show -a+1=1-a by ring] at h
        rw [h]
        ring
  have hnon : 0≤(2:ℝ)^(1-a) := by positivity
  have hsplit : a*log 4*((y^(1-a)-(2:ℝ)^(1-a))/(1-a)) ≤
      a*log 4*(y^(1-a)/(1-a)) := by
    gcongr
    linarith
  rw [saddleWeightedPrimeSum_partialSummation hy]
  refine (add_le_add hY (hI.trans hsplit)).trans_eq ?_
  field_simp
  ring

/-- Fixed exponent bound for the denominator used in the actual equation,
obtained from the preceding partial sum. -/
theorem saddlePrimeSum_upper_fixed {a y : ℝ} (ha : 0<a) (ha1 : a<1) (hy : 2≤y) :
    saddlePrimeSum y a ≤
      ((1-(2:ℝ)^(-a))⁻¹ * (log 4/(1-a))) * y^(1-a) := by
  let C := 1-(2:ℝ)^(-a)
  have hC : 0<C := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hsum : saddlePrimeSum y a ≤ C⁻¹ *
      (∑ p ∈ saddlePrimes y, (p:ℝ)^(-a)*log (p:ℝ)) := by
    unfold saddlePrimeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp : (2:ℝ)≤p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.two_le
    have hpp0 : 0<(p:ℝ) := by linarith
    have hden : C*(p:ℝ)^a ≤ (p:ℝ)^a-1 := by
      have hn := rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hpp (by linarith : -a≤0)
      rw [rpow_neg hpp0.le] at hn
      have hh := mul_le_mul_of_nonneg_right hn (rpow_nonneg hpp0.le a)
      rw [inv_mul_cancel₀ (rpow_pos_of_pos hpp0 a).ne'] at hh
      dsimp [C]
      linarith
    have hlog : 0≤log (p:ℝ) := log_nonneg (by linarith)
    calc
      _ ≤ log (p:ℝ)/(C*(p:ℝ)^a) := div_le_div_of_nonneg_left hlog (by positivity) hden
      _ = _ := by rw [rpow_neg hpp0.le,div_eq_mul_inv,mul_inv_rev]; ring
  exact hsum.trans ((mul_le_mul_of_nonneg_left (saddleWeightedPrimeSum_upper ha ha1 hy)
    (inv_nonneg.mpr hC.le)).trans_eq (by ring))

/-- The lower comparison uses each prime weight at least its
uniform endpoint bound. -/
theorem saddlePrimeSum_lower_theta {a y : ℝ} (ha : 0<a) (hy : 2≤y) :
    θ y/y^a ≤ saddlePrimeSum y a := by
  have hy0 : (0:ℝ)<y := by linarith
  rw [saddle_theta_eq, saddlePrimeSum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp',hpy⟩ := mem_saddlePrimes.mp hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
  have hpa : 0<(p:ℝ)^a-1 := sub_pos.mpr (one_lt_rpow hp1 ha)
  exact div_le_div_of_nonneg_left (log_nonneg hp1.le) hpa
    (by linarith [rpow_le_rpow (by positivity : 0≤(p:ℝ)) hpy ha.le])

theorem saddleTheta_lower_eventually :
    ∀ᶠ y : ℝ in atTop, (log 2/2)*y≤θ y := by
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have ht := (isLittleO_log_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).bound
    (c:=log 2/16) (by positivity)
  filter_upwards [ht,eventually_ge_atTop (4:ℝ)] with y hy hy4
  have hy2 : (2:ℝ)≤y := by linarith
  have hy0 : 0<y := by linarith
  have hs : 1≤√y := Real.le_sqrt_of_sq_le (by linarith)
  have hl : 0≤log y := log_nonneg (by linarith)
  have he : log y ≤ (log 2/16)*√y := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← Real.sqrt_eq_rpow,
      abs_of_nonneg hl,abs_of_nonneg (Real.sqrt_nonneg _)] at hy
    exact hy
  have he' : √y*log y ≤ (log 2/16)*y := by
    calc
      _ ≤ √y*((log 2/16)*√y) := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg y)
      _ = (log 2/16)*(√y)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hy0.le]
  have hlog : log (y+2)≤2*log y := by
    have hsq : y+2≤y^2 := by nlinarith
    have hb := log_le_log (by positivity : 0<y+2) hsq
    simpa [Real.log_pow] using hb
  have hly : log y ≤ √y*log y := by
    simpa using mul_le_mul_of_nonneg_right hs hl
  have hC := Chebyshev.theta_ge' (by linarith : 1≤y)
  nlinarith only [hC,hlog,hly,he',mul_nonneg h2.le (show 0≤y-4 by linarith)]

private theorem saddleCutoff_tendsto {κ : ℕ} (hκ : 0<κ) :
    Tendsto (saddleCutoff κ) atTop atTop := by
  have hp := (tendsto_rpow_atTop (show 0<(κ:ℝ) by exact_mod_cast hκ)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  unfold saddleCutoff
  simpa only [Function.comp_def,Real.rpow_natCast] using hp

private theorem saddleCutoff_pow_div {κ n : ℕ} (hv : 0<log (n:ℝ)) (a : ℝ) :
    (saddleCutoff κ n)^(1-a)/log (n:ℝ)=(log (n:ℝ))^((κ:ℝ)*(1-a)-1) := by
  unfold saddleCutoff
  rw [← rpow_natCast, ← rpow_mul hv.le, rpow_sub hv, rpow_one]

/-- Every fixed test exponent below 1−1/κ lies below the actual saddle
eventually. Only a proved, coarse Chebyshev lower bound is used. -/
theorem smoothSaddle_eventually_lower_test {κ : ℕ} (hκ : 0<κ) {a : ℝ}
    (ha : 0<a) (haL : a<1-1/(κ:ℝ)) :
    ∀ᶠ n : ℕ in atTop, a≤smoothSaddle n (saddleCutoff κ n) := by
  have hk : 0<(κ:ℝ) := by exact_mod_cast hκ
  have hpow : 0<(κ:ℝ)*(1-a)-1 := by
    have hx : 1/(κ:ℝ)<1-a := by linarith
    have hh := (div_lt_iff₀ hk).mp hx
    nlinarith
  let C := log (2:ℝ)/2
  have hc : 0<C := by dsimp [C]; positivity
  have hv : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := ((tendsto_rpow_atTop hpow).comp hv).const_mul_atTop hc
  filter_upwards [(saddleCutoff_tendsto hκ).eventually saddleTheta_lower_eventually,
    saddleCutoff_admissible hκ, eventually_ge_atTop (2:ℕ),hr.eventually_ge_atTop 1]
    with n hθ hn hN hR
  let y := saddleCutoff κ n
  have hN' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hv0 := log_pos hN'
  have hy : 0<y := (by norm_num : (0:ℝ)<2).trans_le hn.1
  change 1 ≤ C*(log (n:ℝ))^((κ:ℝ)*(1-a)-1) at hR
  rw [← saddleCutoff_pow_div hv0 a, ← mul_div_assoc, le_div_iff₀ hv0,one_mul] at hR
  apply (le_smoothSaddle_iff hN' hn.1 ha).mpr
  refine hR.trans ((?_ : C*y^(1-a)≤θ y/y^a).trans (saddlePrimeSum_lower_theta ha hn.1))
  rw [le_div_iff₀ (rpow_pos_of_pos hy _)]
  rw [mul_assoc, ← rpow_add hy, show 1-a+a=1 by ring, rpow_one]
  simpa only [one_mul] using hθ

/-- Every fixed test exponent above 1−1/κ and below one lies above
the actual saddle eventually, by the fixed-exponent Abel bound. -/
theorem smoothSaddle_eventually_upper_test {κ : ℕ} (hκ : 0<κ) {b : ℝ}
    (hb : 0<b) (hb1 : b<1) (hLb : 1-1/(κ:ℝ)<b) :
    ∀ᶠ n : ℕ in atTop, smoothSaddle n (saddleCutoff κ n)≤b := by
  have hk : 0<(κ:ℝ) := by exact_mod_cast hκ
  let r := (κ:ℝ)*(1-b)-1
  have hr : r<0 := by
    have hx : 1-b<1/(κ:ℝ) := by linarith
    have hh := (lt_div_iff₀ hk).mp hx
    dsimp [r]
    nlinarith
  let C := (1-(2:ℝ)^(-b))⁻¹ * (log 4/(1-b))
  have hv : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRp : Tendsto (fun x : ℝ => x^r) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hr))
  have hE : Tendsto (fun n : ℕ => C*(log (n:ℝ))^r) atTop (𝓝 0) := by
    simpa using (hRp.comp hv).const_mul C
  filter_upwards [saddleCutoff_admissible hκ,eventually_ge_atTop (2:ℕ),
    hE.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn hN hE'
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hv0 := log_pos hn'
  change C*(log (n:ℝ))^((κ:ℝ)*(1-b)-1)<1 at hE'
  rw [← saddleCutoff_pow_div hv0 b, ← mul_div_assoc,div_lt_iff₀ hv0,one_mul] at hE'
  have hup := (saddlePrimeSum_upper_fixed hb hb1 hn.1).trans_lt hE'
  by_contra! hh
  have he := (saddlePrimeSum_strictAntiOn hn.1) hb (smoothSaddle_spec hn' hn.1).1 hh
  rw [(smoothSaddle_spec hn' hn.1).2] at he
  exact (lt_asymm he hup)

theorem smoothSaddle_polylog_compact {κ : ℕ} (hk : 3<κ) :
    ∃ a : ℝ, 2/3<a ∧ ∀ᶠ n : ℕ in atTop,
      a≤smoothSaddle n (saddleCutoff κ n) ∧ smoothSaddle n (saddleCutoff κ n)≤1 := by
  have hk' : (3:ℝ)<κ := by exact_mod_cast hk
  have hk0 : (0:ℝ)<κ := by linarith
  let L : ℝ := 1-1/(κ:ℝ)
  have hL : 2/3<L := by
    have hh : 1/(κ:ℝ)<1/3 := (div_lt_iff₀ hk0).mpr (by linarith)
    dsimp [L]
    linarith
  have hL1 : L<1 := by dsimp [L]; linarith [div_pos (one_pos) hk0]
  let a : ℝ := (2/3+L)/2
  let b : ℝ := (1+L)/2
  have a0 : 2/3<a := by dsimp [a]; linarith
  have aL : a<L := by dsimp [a]; linarith
  have Lb : L<b := by dsimp [b]; linarith
  have b1 : b<1 := by dsimp [b]; linarith
  refine ⟨a,a0,?_⟩
  filter_upwards [smoothSaddle_eventually_lower_test (by omega : 0<κ) (by linarith : 0<a) aL,
    smoothSaddle_eventually_upper_test (by omega : 0<κ) (by linarith : 0<b) b1 Lb]
    with n hn hn'
  exact ⟨hn,hn'.trans b1.le⟩

end
end Patience.Sharp
