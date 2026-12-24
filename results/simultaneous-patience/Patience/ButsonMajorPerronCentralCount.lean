module
public import Patience.ButsonMajorPerronGaussianBound

/-! # Short central contour with an explicit long-damping input -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
noncomputable section

private theorem central_line_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem central_line_im (a t : ℝ) : (smoothPerronLine a t).im=t := by
  simp [smoothPerronLine,Complex.add_im,Complex.mul_im]

/-- The Gaussian window reduction from the actual Euler-family bound
on its only undecayed frequency band. -/
theorem smoothPerronNearMass_gaussian_estimate {x a Z η : ℝ}
    (hx : 0<x) (ha : 0<a) (ha₁ : a≤1) (hZ : 1≤Z) (hη : 0≤η) (y : ℝ)
    (hm : ∀ t : ℝ, 1≤|t| → |t|≤Z^2 →
      ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ η*friableRealZeta y a) :
    smoothPerronNearMass x y a Z⁻¹ ≤ exp (2:ℝ)*friableRealZeta y a *
      ((2+2*√π)/(√(2*π)*Z)+η) := by
  let N := smoothPerronNearMass x y a Z⁻¹
  let G := smoothPerronGaussianMass x y Z
  let D := √(2*π)*Z
  let K := (2+2*√π)/D + η
  have hZ₀ : 0<Z := zero_lt_one.trans_le hZ
  have hD : 0<D := by unfold D; positivity
  have hA : 0<x^a := by positivity
  have hK : 0≤K := by unfold K; positivity
  have hG : 0≤G := tsum_nonneg (fun _ => (exp_pos _).le)
  have H := smoothPerronGaussianMass_le_norm_integral hx ha hZ₀ y
  have HM := smoothPerronGaussian_norm_three_ranges ha hZ hη y hm
  have hval : exp (-(1/2:ℝ))≤exp (-a^2/(2*Z^2)) := by
    apply exp_le_exp.mpr
    have hsq : a^2≤Z^2 := pow_le_pow_left₀ ha.le (ha₁.trans hZ) 2
    have hh := (div_le_iff₀ (by positivity : 0<2*Z^2)).mpr
      (show a^2≤(1/2:ℝ)*(2*Z^2) by linarith only [hsq,show (1/2:ℝ)*(2*Z^2)=Z^2 by ring])
    linarith only [hh,show (-a^2:ℝ)/(2*Z^2)= -(a^2/(2*Z^2)) by ring]
  have hMass : (D*exp (-(1/2:ℝ)))*G ≤ x^a*friableRealZeta y a * (D*K) := by
    calc
      _ ≤ (D*exp (-a^2/(2*Z^2)))*G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hval hD.le) hG
      _ ≤ x^a*(friableRealZeta y a*(2+η*D+2*√π)) :=
        H.trans (mul_le_mul_of_nonneg_left HM hA.le)
      _ = _ := by unfold K; field_simp; ring
  have hGbound : G ≤ x^a*friableRealZeta y a*K*exp (1/2:ℝ) := by
    have h : exp (-(1/2:ℝ))*G ≤ x^a*friableRealZeta y a*K := by
      apply (mul_le_mul_iff_right₀ hD).mp
      calc
        _ = (D*exp (-(1/2:ℝ)))*G := by ring
        _ ≤ _ := hMass
        _ = _ := by ring
    have H := mul_le_mul_of_nonneg_right h (exp_pos (1/2)).le
    have he : exp (-(1/2:ℝ))*exp (1/2) = 1 := by rw [← exp_add]; norm_num
    rwa [mul_comm (exp (-(1/2:ℝ))) G,mul_assoc,he,mul_one] at H
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    x^a*N ≤ exp (3/2:ℝ)*G := by exact smoothPerronNearMass_le_gaussian hx ha ha₁ hZ y
    _ ≤ exp (3/2:ℝ)*(x^a*friableRealZeta y a*K*exp (1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left hGbound (exp_pos _).le
    _ = _ := by
      change _ = x^a*(exp (2:ℝ)*friableRealZeta y a*K)
      rw [show exp (2:ℝ) = exp (3/2:ℝ)*exp (1/2:ℝ) by rw [← exp_add]; norm_num]
      ring

/-- Reducing the actual contour to the short source segment. The crude
linear-in-height estimate suffices when the power saving is arbitrary. -/
theorem smoothPerronContour_sub_central {x a y T η : ℝ}
    (hx : 0<x) (ha : 0<a) (hy : 2≤y) (hη : 0≤η) (hT : (log y)⁻¹≤T)
    (hdamp : ∀ t : ℝ, (log y)⁻¹≤|t| → |t|≤T →
      ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ η*friableRealZeta y a) :
    ‖smoothPerronContour x y a T-smoothPerronContour x y a (log y)⁻¹‖ ≤
      x^a*friableRealZeta y a*(η*T/(π*a)) := by
  let S := Icc (-T) T
  let Q := Icc (-(log y)⁻¹) (log y)⁻¹
  let R := S \ Q
  let f (t : ℝ) := Complex.exp (smoothPerronLine a t*(log x:ℂ))*
    smoothPerronEuler y (smoothPerronLine a t)/smoothPerronLine a t
  have hL : 0<log y := log_pos (by linarith)
  have hT₀ : 0<T := (inv_pos.mpr hL).trans_le hT
  have hsub : Q⊆S := fun _ h => ⟨(neg_le_neg hT).trans h.1,h.2.trans hT⟩
  have hQm : MeasurableSet Q := measurableSet_Icc
  have hRm : MeasurableSet R := measurableSet_Icc.diff hQm
  have hLine : Continuous (smoothPerronLine a) := by unfold smoothPerronLine; fun_prop
  have hLine₀ (t : ℝ) : smoothPerronLine a t≠0 := by
    intro h
    exact ha.ne' (by simpa only [central_line_re,Complex.zero_re] using congrArg Complex.re h)
  have hf : Continuous f := by
    unfold f
    apply Continuous.div _ hLine hLine₀
    apply Continuous.mul (by fun_prop)
    unfold smoothPerronEuler
    apply continuous_finsetProd
    intro p hp
    have H : Continuous (fun t => 1-smoothPerronGeo p (smoothPerronLine a t)) := by
      unfold smoothPerronGeo
      fun_prop
    exact H.inv₀ (fun t h => by
      have hh := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1
        (z:=smoothPerronLine a t) (by simpa only [central_line_re] using ha)
      rw [← sub_eq_zero.mp h,norm_one] at hh
      exact (lt_irrefl _) hh)
  have hfI : IntegrableOn f S := hf.continuousOn.integrableOn_Icc
  have hsplit : (∫ t in R, f t) = (∫ t in S, f t) - ∫ t in Q, f t := by
    unfold R
    exact setIntegral_sdiff hQm hfI hsub
  have hS₁ := (friableRealZeta_pos y ha).le
  have hb (t : ℝ) (ht : t∈R) : ‖f t‖ ≤ x^a*(η*friableRealZeta y a)/a := by
    have ht₁ : (log y)⁻¹≤|t| := by
      by_contra! h
      exact ht.2 (abs_le.mp h.le)
    have ht₂ : |t|≤T := abs_le.mpr ht.1
    have hz : a≤‖smoothPerronLine a t‖ := by
      simpa only [central_line_re] using Complex.re_le_norm (smoothPerronLine a t)
    unfold f
    rw [norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,central_line_re,mul_comm a,← rpow_def_of_pos hx]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hdamp t ht₁ ht₂) (by positivity)) ha hz
  have hB₀ : 0≤x^a*(η*friableRealZeta y a)/a := by positivity
  have hh : ‖∫ t in R, f t‖ ≤ (x^a*(η*friableRealZeta y a)/a)*(2*T) := by
    have hRfinite : volume R<⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_Icc_lt_top
    calc
      _ ≤ (x^a*(η*friableRealZeta y a)/a)*(volume.real R) :=
        norm_setIntegral_le_of_norm_le_const hRfinite hb
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB₀
        have h := measureReal_mono (μ:=volume) (show R⊆S from sdiff_subset) measure_Icc_lt_top.ne
        unfold S at h
        rw [Real.volume_real_Icc_of_le (by linarith : -T≤T)] at h
        linarith
  unfold smoothPerronContour
  change ‖(2*(π:ℂ))⁻¹*(∫ t in S,f t)-(2*(π:ℂ))⁻¹*(∫ t in Q,f t)‖≤_
  rw [← mul_sub,← hsplit,norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  ring

/-- The source short central contour with a coarse inverse-square-root
error, sufficient for count-model comparison. The actual relative
long-frequency saving is isolated and can be discharged in the
restricted polylog ranges. -/
theorem smoothPerronContour_short_count_error {b : ℝ} (hb : 0<b) :
    ∃ C : ℝ, 0<C ∧ ∀ (x y a T η : ℝ), 0<x → 2≤y → 1≤log y → b≤a → a≤1 →
      1≤T → 0≤η → η≤(T^2)⁻¹ →
      (∀ t : ℝ, (log y)⁻¹≤|t| → |t|≤T →
        ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ η*friableRealZeta y a) →
      ‖smoothPerronContour x y a (log y)⁻¹-(friableCountReal x y:ℂ)‖ ≤
        C*(x^a*friableRealZeta y a)/√T := by
  let K := (2+2*√π)/√(2*π)
  let C := 2*(1+exp (2:ℝ)*(K+1)) + (π*b)⁻¹
  have hK : 0≤K := by unfold K; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x y a T η hx hy hl ha ha₁ hT hη hη₂ hdamp
  have ha₀ := hb.trans_le ha
  have ht₀ : 0<T := zero_lt_one.trans_le hT
  let D := √T
  have hD : 1≤D := Real.le_sqrt_of_sq_le (by simpa using hT)
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hDsq : D^2=T := sq_sqrt ht₀.le
  have hl₀ : 0<log y := zero_lt_one.trans_le hl
  have hl₁ := (inv_le_one₀ hl₀).mpr hl
  have hηD : η≤D⁻¹ := hη₂.trans (inv_anti₀ hD₀ (by
    have h := pow_le_pow_right₀ hD (show 1≤4 by decide)
    rw [pow_one, show D^4=T^2 by rw [← hDsq]; ring] at h
    exact h))
  have hηT : η*T≤D⁻¹ := by
    calc
      _ ≤ (T^2)⁻¹*T := mul_le_mul_of_nonneg_right hη₂ ht₀.le
      _ = T⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ hD₀ (by
        rw [← hDsq]
        exact le_self_pow₀ hD (by decide))
  let S := friableRealZeta y a
  let A := x^a*S
  have hS : 0<S := friableRealZeta_pos y ha₀
  have hA : 0<A := by unfold A; positivity
  have hm (t : ℝ) (ht₁ : 1≤|t|) (ht₂ : |t|≤D^2) :
      ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ η*S := by
    apply hdamp t (hl₁.trans ht₁)
    rwa [← hDsq]
  have hNear := smoothPerronNearMass_gaussian_estimate hx ha₀ ha₁ hD hη y hm
  have hN : smoothPerronNearMass x y a D⁻¹ ≤ exp (2:ℝ)*S*((K+1)/D) := by
    refine hNear.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hRewrite : (2+2*√π)/(√(2*π)*D)=K/D := by
      rw [← div_div]
    rw [hRewrite,add_div,one_div]
    exact add_le_add_right hηD _
  have hfar := smoothPerronContour_count_error_sqrt hx ha₀ ht₀ y
  have hfBound : ‖smoothPerronContour x y a T-(friableCountReal x y:ℂ)‖ ≤
      2*(1+exp (2:ℝ)*(K+1))*A/D := by
    refine hfar.trans ?_
    change 2*x^a*(S/D+smoothPerronNearMass x y a D⁻¹)≤_
    calc
      _ ≤ 2*x^a*(S/D+exp (2:ℝ)*S*((K+1)/D)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hN _) (by positivity)
      _ = _ := by unfold A; ring
  have hlong := smoothPerronContour_sub_central hx ha₀ hy hη (hl₁.trans hT) hdamp
  have hlongB : ‖smoothPerronContour x y a T-smoothPerronContour x y a (log y)⁻¹‖ ≤
      (π*b)⁻¹*A/D := by
    refine hlong.trans ?_
    change A*(η*T/(π*a))≤_
    have hpA : 0<π*a := by positivity
    have hpB : 0<π*b := by positivity
    have hden : π*b≤π*a := mul_le_mul_of_nonneg_left ha pi_pos.le
    calc
      _ ≤ A*(D⁻¹/(π*a)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hηT hpA.le) hA.le
      _ ≤ A*(D⁻¹/(π*b)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (inv_nonneg.mpr hD₀.le) hpB hden) hA.le
      _ = _ := by ring
  have he := norm_sub_le
    (smoothPerronContour x y a (log y)⁻¹-smoothPerronContour x y a T)
    ((friableCountReal x y:ℂ)-smoothPerronContour x y a T)
  calc
    _ ≤ ‖smoothPerronContour x y a T-smoothPerronContour x y a (log y)⁻¹‖+
        ‖smoothPerronContour x y a T-(friableCountReal x y:ℂ)‖ := by
      simpa only [sub_sub_sub_cancel_right,norm_sub_rev] using he
    _ ≤ _ := add_le_add hlongB hfBound |>.trans_eq (by unfold C D A; ring)

end
end Patience.Sharp
