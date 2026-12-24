module
public import Patience.ButsonMajorPerronMellinCentralError
public import Patience.ButsonMajorPerronGaussianMoments

/-! # Actual signed weighted Gaussian evaluation relative to true count contour -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The full weighted contour equals the exact unweighted short
contour times the real-saddle multiplier, with a quantitative
Gaussian remainder. In this comparison the unweighted central
integral is retained exactly. The leading weighted correction is
odd and vanishes on the actual signed interval. -/
theorem smoothPerronFullWeightedContour_sub_central_factor {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ x y δ : ℝ, 1<x → 2≤y → 1≤log y →
      b≤smoothSaddle x y → smoothSaddle x y≤1 →
      let a := smoothSaddle x y
      let V := smoothPerronRealVariance y a
      let H := (log y)⁻¹
      ‖smoothPerronFullWeightedContour x y a H δ-
        smoothMellinWave (δ*x) (a:ℂ)*smoothPerronContour x y a H‖ ≤
        C*friableSaddleMainModel x y*(1+|δ*x|)^(ε-a)*(log y/V) := by
  have hb₀ : 0<b := hε.trans hb
  obtain ⟨K,hK,hW⟩ := smoothPerron_weighted_pointwise_central hε hb
  let d := 1-(2:ℝ)^(-b)
  let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  let m₂ := ∫ t : ℝ, t^2*exp (-c*t^2)
  let m₄ := ∫ t : ℝ, t^4*exp (-c*t^2)
  have hm₂ : 0≤m₂ := integral_nonneg (fun _ => by positivity)
  have hm₄ : 0≤m₄ := integral_nonneg (fun _ => by positivity)
  let C := K*(m₂+m₄+1)/√(2*π)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x y δ hx hy hly ha ha₁
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let H := (log y)⁻¹
  let S := √V
  let ell := δ*x
  let Q := (1+|ell|)^(ε-a)
  let A := x^a*friableRealZeta y a
  let z := smoothPerronLine a
  let X := smoothPerronSignedKernel x y
  let F (t : ℝ) := smoothMellinWave ell (z t)-smoothMellinWave ell (a:ℂ)
  let J (t : ℝ) :=
    ((exp (-(V*t^2/2)):ℝ):ℂ)*
      ((t:ℂ)*(Complex.I*(smoothMellinMoment ell 0 (a:ℂ)+(a:ℂ)*smoothMellinMoment ell 1 (a:ℂ))))
  let G (t : ℝ) := exp (-(c*V)*t^2)
  let U (t : ℝ) := X t*F t
  have ha₀ : 0<a := hb₀.trans_le ha
  have hA : 0<A := mul_pos (rpow_pos_of_pos (zero_lt_one.trans hx) _) (friableRealZeta_pos y ha₀)
  have hV : 0<V := by
    unfold V
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact friableSaddleVariance_pos hy ha₀
  have hS : 0<S := sqrt_pos.mpr hV
  have hS₂ : S^2=V := sq_sqrt hV.le
  have hY : 0<log y := zero_lt_one.trans_le hly
  have hH : 0<H := inv_pos.mpr hY
  have hH₁ : -H≤H := by linarith
  have hQ : 0≤Q := by unfold Q; positivity
  have hzR (t : ℝ) : (z t).re=a := by simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hz₀ (t : ℝ) : z t≠0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hzR,Complex.zero_re] at hh
    exact ha₀.ne' hh
  have hz : Continuous z := by unfold z smoothPerronLine; fun_prop
  have hPhi : Continuous (fun t => smoothMellinWave ell (z t)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (hasDerivAt_smoothMellinWave (by rwa [hzR] : 0<(z t).re) ell).continuousAt.comp hz.continuousAt)
  have hF : Continuous F := hPhi.sub continuous_const
  have hPhase : Continuous (fun t => smoothPerronPhase x y (z t)) := by
    unfold smoothPerronPhase
    have hlog : Continuous (fun t => smoothPerronLog y (z t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (smoothPerronLog_hasDerivAt y (by rwa [hzR] : 0<(z t).re)).continuousAt.comp hz.continuousAt)
    exact (hz.mul_const _).add hlog
  have hX : Continuous X := by
    unfold X smoothPerronSignedKernel
    exact ((hPhase.sub continuous_const).cexp).mul (continuous_const.div hz hz₀)
  have hU : Continuous U := hX.mul hF
  have hJ : Continuous J := by unfold J; fun_prop
  have hJ₀ : (∫ t in -H..H,J t)=0 := smoothPerron_gaussian_linear_integral H V _
  have hPoint (t : ℝ) (ht : t∈Ioc (-H) H) :
      ‖U t-J t‖≤K*Q*(t^2*G t+log y*V*(t^4*G t)) := by
    have ht₀ : |t|≤H := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have ht' : |t| * log y≤1 := by
      have hh := mul_le_mul_of_nonneg_right ht₀ hY.le
      rwa [show H*log y=1 from inv_mul_cancel₀ hY.ne'] at hh
    have hh := hW x y ell t hx hy hly ha ha₁ ht'
    refine (le_of_eq ?_).trans (hh.trans_eq ?_)
    · congr 1
      unfold U X F J
      ring
    · unfold G
      change K*Q*exp (-c*V*t^2)*(t^2+log y*V*t^4)=_
      rw [show -c*V= -(c*V) by ring]
      ring
  have hG₂ : Integrable (fun t => t^2*G t) := by
    simpa only [G] using smoothPerron_gaussian_moment_integrable (mul_pos hc hV) 1
  have hG₄ : Integrable (fun t => t^4*G t) := by
    simpa only [G] using smoothPerron_gaussian_moment_integrable (mul_pos hc hV) 2
  let R (t : ℝ) := K*Q*(t^2*G t+log y*V*(t^4*G t))
  have hR : Integrable R := (hG₂.add (hG₄.const_mul _)).const_mul _
  have hR₀ : ∀ t, 0≤R t := fun t => by unfold R; positivity
  have hI : ‖∫ t in -H..H,U t‖≤K*Q*(m₂+m₄+1)*(log y)/(V*S) := by
    have he : (∫ t in -H..H,U t)=(∫ t in -H..H,U t-J t) := by
      rw [intervalIntegral.integral_sub (hU.intervalIntegrable _ _) (hJ.intervalIntegrable _ _),
        hJ₀,sub_zero]
    rw [he]
    calc
      _ ≤ ∫ t in -H..H,R t := intervalIntegral.norm_integral_le_of_norm_le hH₁
        (Filter.Eventually.of_forall hPoint) hR.intervalIntegrable
      _ ≤ ∫ t : ℝ,R t := by
        rw [intervalIntegral.integral_of_le hH₁]
        exact setIntegral_le_integral hR (Filter.Eventually.of_forall hR₀)
      _ = K*Q*(m₂/S^3+log y*V*(m₄/S^5)) := by
        unfold R
        rw [integral_const_mul,integral_add hG₂ (hG₄.const_mul _),integral_const_mul]
        have H2 := smoothPerron_gaussian_moment_scale hc hV 1
        have H4 := smoothPerron_gaussian_moment_scale hc hV 2
        change (∫ t : ℝ,t^2*G t)=m₂/S^3 at H2
        change (∫ t : ℝ,t^4*G t)=m₄/S^5 at H4
        rw [H2,H4]
      _ ≤ _ := by
        have h3 : S^3=V*S := by rw [pow_succ,hS₂]
        have h5 : S^5=V*(V*S) := by
          rw [← hS₂]
          ring
        rw [h3,h5,show log y*V*(m₄/(V*(V*S)))=log y*m₄/(V*S) by field_simp]
        rw [← add_div,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hs₁ : m₂≤(log y)*m₂ := by simpa using mul_le_mul_of_nonneg_right hly hm₂
        have hs₂ : m₂+log y*m₄≤(m₂+m₄+1)*log y := by nlinarith only [hs₁,hY]
        rw [mul_assoc (K*Q)]
        exact mul_le_mul_of_nonneg_left hs₂ (mul_nonneg hK.le hQ)
  let B := (2*(π:ℂ))⁻¹ * ((A:ℂ)/(a:ℂ))
  have heC : smoothPerronFullWeightedContour x y a H δ-
      smoothMellinWave ell (a:ℂ)*smoothPerronContour x y a H =
      B*∫ t in -H..H,U t := by
    let f (t : ℝ) := Complex.exp (z t*(log x:ℂ))*smoothPerronEuler y (z t)/(z t)
    have hEq (t : ℝ) : f t=((A:ℂ)/(a:ℂ))*X t := by
      have hh := smoothPerronSignedKernel_eq_euler (τ:=t) (zero_lt_one.trans hx) ha₀
      change X t=((a:ℂ)/(A:ℂ))*f t at hh
      rw [hh]
      have hAc : (A:ℂ)≠0 := by exact_mod_cast hA.ne'
      have hac : (a:ℂ)≠0 := by exact_mod_cast ha₀.ne'
      field_simp
    have h1 : smoothPerronContour x y a H = B * ∫ t in -H..H,X t := by
      unfold smoothPerronContour
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hH₁]
      change (2*(π:ℂ))⁻¹*(∫ t in -H..H,f t)=_
      simp_rw [hEq,intervalIntegral.integral_const_mul]
      unfold B
      ring
    have h2 : smoothPerronFullWeightedContour x y a H δ =
        B*∫ t in -H..H,X t*smoothMellinWave ell (z t) := by
      unfold smoothPerronFullWeightedContour
      change (2*(π:ℂ))⁻¹*(∫ t in -H..H,
        smoothPerronEuler y (z t)*(weightedPower x (z t)/(z t))*smoothMellinWave ell (z t))=_
      have hQ (t : ℝ) : smoothPerronEuler y (z t)*(weightedPower x (z t)/(z t))=f t := by
        unfold f weightedPower
        ring
      simp_rw [hQ,hEq,mul_assoc,intervalIntegral.integral_const_mul]
      unfold B
      ring
    rw [h1,h2]
    unfold U F
    simp_rw [mul_sub]
    have h1I : IntervalIntegrable (fun t => X t*smoothMellinWave ell (z t)) volume (-H) H :=
      (hX.mul hPhi).intervalIntegrable _ _
    have h2I : IntervalIntegrable (fun t => X t*smoothMellinWave ell (a:ℂ)) volume (-H) H :=
      (hX.mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1I h2I,intervalIntegral.integral_mul_const]
    ring
  have hBn : ‖B‖=A/(2*π*a) := by
    unfold B
    rw [norm_mul,norm_inv,norm_mul,norm_div,
      show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_pos hA,abs_of_pos ha₀]
    ring
  rw [heC,norm_mul,hBn]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  unfold C friableSaddleMainModel
  change _ = (K*(m₂+m₄+1)/√(2*π))*(A/(a*√(2*π*friableSaddleVariance y a)))*Q*(log y/V)
  rw [← smoothPerronRealVariance_eq_friableSaddleVariance]
  change _ = (K*(m₂+m₄+1)/√(2*π))*(A/(a*√(2*π*V)))*Q*(log y/V)
  rw [Real.sqrt_mul (by positivity : (0:ℝ)≤2*π)]
  field_simp
  unfold S
  rw [Real.sq_sqrt (by positivity : (0:ℝ)≤2*π)]
  ring

end
end Patience.Sharp
