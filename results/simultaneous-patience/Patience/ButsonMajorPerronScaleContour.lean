module
public import Patience.ButsonMajorPerronScaleKernel
public import Patience.ButsonMajorPerronGaussianMoments
public import Patience.ButsonMinorPointScalingModel
public import Patience.ButsonMinorPointVarianceBridge

/-! # The actual fixed-saddle contour scaling for small divisor changes -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The actual common short contours at x and rx, at the same
positive saddle, have relative error of order (log y)^2/V when
the logarithmic cutoff ratio is at most B log y. -/
theorem smoothPerronContour_small_scale_at_anchor {b B : ℝ} (hb : 0<b) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ (x y r : ℝ), 1<x → 2≤y → 1≤log y →
      b≤smoothSaddle x y → 0<r → |log r|≤B*log y →
      let a := smoothSaddle x y
      let V := smoothPerronRealVariance y a
      let H := (log y)⁻¹
      ‖smoothPerronContour (r*x) y a H-((r^a:ℝ):ℂ)*smoothPerronContour x y a H‖ ≤
        C*r^a*friableSaddleMainModel x y*((log y)^2/V) := by
  obtain ⟨K,hK,hW⟩ := smoothPerronScaleKernel_bound hb hB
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
  intro x y r hx hy hly ha hr hrL
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let H := (log y)⁻¹
  let S := √V
  let ell := log r
  let A := x^a*friableRealZeta y a
  let z := smoothPerronLine a
  let X := smoothPerronSignedKernel x y
  let F (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I*(ell:ℂ))-1
  let J (t : ℝ) := ((exp (-(V*t^2/2)):ℝ):ℂ)*((t:ℂ)*(Complex.I*(ell:ℂ)))
  let G (t : ℝ) := exp (-(c*V)*t^2)
  let U (t : ℝ) := X t*F t
  have ha₀ : 0<a := hb.trans_le ha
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
  have hzR (t : ℝ) : (z t).re=a := by simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hz₀ (t : ℝ) : z t≠0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hzR,Complex.zero_re] at hh
    exact ha₀.ne' hh
  have hz : Continuous z := by unfold z smoothPerronLine; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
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
      ‖U t-J t‖≤K*(log y)^2*(t^2*G t+V*(t^4*G t)) := by
    have ht₀ : |t|≤H := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have ht' : |t| * log y≤1 := by
      have hh := mul_le_mul_of_nonneg_right ht₀ hY.le
      rwa [show H*log y=1 from inv_mul_cancel₀ hY.ne'] at hh
    refine (hW x y t ell hx hy hly ha ht' hrL).trans_eq ?_
    unfold G
    change K*(log y)^2*exp (-c*V*t^2)*(t^2+V*t^4)=_
    rw [show -c*V= -(c*V) by ring]
    ring
  have hG₂ : Integrable (fun t => t^2*G t) := by
    simpa only [G] using smoothPerron_gaussian_moment_integrable (mul_pos hc hV) 1
  have hG₄ : Integrable (fun t => t^4*G t) := by
    simpa only [G] using smoothPerron_gaussian_moment_integrable (mul_pos hc hV) 2
  let R (t : ℝ) := K*(log y)^2*(t^2*G t+V*(t^4*G t))
  have hR : Integrable R := (hG₂.add (hG₄.const_mul _)).const_mul _
  have hR₀ : ∀ t, 0≤R t := fun t => by unfold R; positivity
  have hI : ‖∫ t in -H..H,U t‖≤K*(log y)^2*(m₂+m₄+1)/(V*S) := by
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
      _ = K*(log y)^2*(m₂/S^3+V*(m₄/S^5)) := by
        unfold R
        rw [integral_const_mul,integral_add hG₂ (hG₄.const_mul _),integral_const_mul]
        have H2 := smoothPerron_gaussian_moment_scale hc hV 1
        have H4 := smoothPerron_gaussian_moment_scale hc hV 2
        change (∫ t : ℝ,t^2*G t)=m₂/S^3 at H2
        change (∫ t : ℝ,t^4*G t)=m₄/S^5 at H4
        rw [H2,H4]
      _ ≤ _ := by
        have h3 : S^3=V*S := by rw [pow_succ,hS₂]
        have h5 : S^5=V*(V*S) := by rw [← hS₂]; ring
        rw [h3,h5,show V*(m₄/(V*(V*S)))=m₄/(V*S) by field_simp,
          ← add_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
  let B₀ := (2*(π:ℂ))⁻¹ * ((A:ℂ)/(a:ℂ)) * ((r^a:ℝ):ℂ)
  have heC : smoothPerronContour (r*x) y a H-((r^a:ℝ):ℂ)*smoothPerronContour x y a H =
      B₀*∫ t in -H..H,U t := by
    let f (w t : ℝ) := Complex.exp (z t*(log w:ℂ))*smoothPerronEuler y (z t)/(z t)
    have hEq (t : ℝ) : f x t=((A:ℂ)/(a:ℂ))*X t := by
      have hh := smoothPerronSignedKernel_eq_euler (τ:=t) (zero_lt_one.trans hx) ha₀
      change X t=((a:ℂ)/(A:ℂ))*f x t at hh
      rw [hh]
      have hAc : (A:ℂ)≠0 := by exact_mod_cast hA.ne'
      have hac : (a:ℂ)≠0 := by exact_mod_cast ha₀.ne'
      field_simp
    have hShift (t : ℝ) : f (r*x) t=((r^a:ℝ):ℂ)*f x t*(1+F t) := by
      unfold f F ell
      rw [log_mul hr.ne' (zero_lt_one.trans hx).ne',Complex.ofReal_add,mul_add,Complex.exp_add]
      have hEx : Complex.exp (z t*(log r:ℂ)) =
        ((r^a:ℝ):ℂ)*Complex.exp ((t:ℂ)*Complex.I*(log r:ℂ)) := by
        unfold z smoothPerronLine
        rw [add_mul,Complex.exp_add,← Complex.ofReal_mul,← Complex.ofReal_exp,
          mul_comm a,← rpow_def_of_pos hr]
      rw [hEx]
      ring
    have hContour (w : ℝ) : smoothPerronContour w y a H = (2*(π:ℂ))⁻¹ * ∫ t in -H..H,f w t := by
      unfold smoothPerronContour
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hH₁]
    rw [hContour,hContour]
    simp_rw [hShift,hEq]
    have hh (t : ℝ) : ((r^a:ℝ):ℂ)*((A:ℂ)/(a:ℂ)*X t)*(1+F t) =
        (((r^a:ℝ):ℂ)*((A:ℂ)/(a:ℂ)))*(X t+U t) := by unfold U; ring
    simp_rw [hh,intervalIntegral.integral_const_mul]
    have hI₁ : IntervalIntegrable X volume (-H) H := hX.intervalIntegrable _ _
    have hI₂ : IntervalIntegrable U volume (-H) H := hU.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hI₁ hI₂]
    unfold B₀
    ring
  have hBn : ‖B₀‖=A/(2*π*a)*r^a := by
    unfold B₀
    rw [norm_mul,norm_mul,norm_inv,norm_mul,norm_div,
      show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos pi_pos,abs_of_pos hA,abs_of_pos ha₀,abs_of_pos (rpow_pos_of_pos hr a)]
    ring
  rw [heC,norm_mul,hBn]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  unfold C friableSaddleMainModel
  change _ = (K*(m₂+m₄+1)/√(2*π))*r^a*(A/(a*√(2*π*friableSaddleVariance y a)))*((log y)^2/V)
  rw [← smoothPerronRealVariance_eq_friableSaddleVariance]
  change _ = (K*(m₂+m₄+1)/√(2*π))*r^a*(A/(a*√(2*π*V)))*((log y)^2/V)
  rw [Real.sqrt_mul (by positivity : (0:ℝ)≤2*π)]
  field_simp
  unfold S
  rw [Real.sq_sqrt (by positivity : (0:ℝ)≤2*π)]

end
end Patience.Sharp
