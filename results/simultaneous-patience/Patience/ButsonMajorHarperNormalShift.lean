module
public import Patience.ButsonMajorHarperNormalLog
public import Patience.ButsonMinorPointCharacterContour
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Harper's actual finite normal-character contour shift

Harper, arXiv:1208.5992v1, proof of Proposition 1. Only the
bound on the actual logarithmic derivative on the shifted
rectangle is assumed. This is not a proof of the zero-free
region or the prime-sum input. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory Real Filter
open scoped Interval Topology
noncomputable section

private def normalShiftF (x y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (z : ℂ) :=
  Complex.exp (z*(log x:ℂ))*smoothCharacterEuler y χ z/z

private theorem normalShift_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem normalShift_im (a t : ℝ) : (smoothPerronLine a t).im=t := by
  simp [smoothPerronLine,Complex.add_im,Complex.mul_im]

private theorem normalShiftF_differentiable (x y : ℝ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (normalShiftF x y χ) z := by
  have hne : z≠0 := by intro h; simp [h] at hz
  have he : smoothCharacterEuler y χ =ᶠ[𝓝 z] fun s => Complex.exp (smoothCharacterLog y χ s) := by
    have hP : {s : ℂ | 0<s.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    filter_upwards [hP] with s h
    exact (smoothCharacterLog_exp y χ h).symm
  unfold normalShiftF
  exact ((differentiableAt_id.mul_const _).cexp.mul
    ((smoothCharacterLog_hasDerivAt y χ hz).cexp.differentiableAt.congr_of_eventuallyEq
      he)).div differentiableAt_id hne

private theorem normalShift_rectangle {x y a b T : ℝ} {m : ℕ}
    (χ : DirichletCharacter ℂ m) (ha : 0<a) (hab : a≤b) :
    (∫ r in a..b, normalShiftF x y χ (smoothPerronLine r (-T))) -
    (∫ r in a..b, normalShiftF x y χ (smoothPerronLine r T)) +
    Complex.I • (∫ t in -T..T, normalShiftF x y χ (smoothPerronLine b t)) -
    Complex.I • (∫ t in -T..T, normalShiftF x y χ (smoothPerronLine a t)) = 0 := by
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (normalShiftF x y χ) (smoothPerronLine a (-T)) (smoothPerronLine b T)
  rw [normalShift_re,normalShift_re,normalShift_im,normalShift_im] at hh
  apply hh
  intro z hz
  have h := hz.1
  rw [uIcc_of_le hab] at h
  exact (normalShiftF_differentiable x y χ (ha.trans_le h.1)).differentiableWithinAt

/-- Actual contour bound from the literal Harper log-derivative bound.
This keeps an elementary T/a on the vertical side rather than optimizing
it to a logarithm; the exponential dominates every fixed polylog height. -/
theorem smoothCharacterContour_le_of_horizontal_slope {m : ℕ}
    (χ : DirichletCharacter ℂ m) {x y a b T : ℝ}
    (hx : 1≤x) (ha : 0<a) (hab : a≤b) (hT : 0<T)
    (hs : ∀ r∈Ico a b, ∀ t∈Icc (-T) T,
      ‖smoothCharacterLogSlope y χ (smoothPerronLine r t)‖≤log x/2) :
    ‖smoothCharacterContour x y b T χ‖ ≤
      (x^b*friableRealZeta y b)/π*
        (T/a*exp (-(b-a)*log x/2)+(b-a)/T) := by
  let M := x^b*friableRealZeta y b
  let D := exp (-(b-a)*log x/2)
  have hM : 0<M := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (friableRealZeta_pos _ (ha.trans_le hab))
  have hs₀ : -T≤T := by linarith
  have hNum (r : ℝ) (hr : r∈Icc a b) (t : ℝ) (ht : t∈Icc (-T) T) :
      ‖Complex.exp (smoothPerronLine r t*(log x:ℂ))*
        smoothCharacterEuler y χ (smoothPerronLine r t)‖ ≤
      M*exp (-(b-r)*log x/2) := by
    exact smoothCharacterEuler_horizontal_numerator χ y t (zero_lt_one.trans_le hx)
      (ha.trans_le hr.1) hr.2 (fun u hu => hs u ⟨hr.1.trans hu.1,hu.2⟩ t ht)
  let F (r t : ℝ) := normalShiftF x y χ (smoothPerronLine r t)
  let E (t : ℝ) := ∫ r in a..b, F r t
  let V (r : ℝ) := ∫ t in -T..T, F r t
  have hH (t : ℝ) (ht : t∈Icc (-T) T) (ht' : |t|=T) : ‖E t‖≤M/T*(b-a) := by
    unfold E
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=M/T) ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    intro r hr
    have hr' : r∈Icc a b := Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hr)
    have hden : T≤‖smoothPerronLine r t‖ := by
      simpa only [normalShift_im,ht'] using Complex.abs_im_le_norm (smoothPerronLine r t)
    have hn := hNum r hr' t ht
    have hD : exp (-(b-r)*log x/2)≤1 := by
      rw [← exp_zero]
      exact exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hr'.2))
          (log_nonneg hx)) (by norm_num))
    unfold F normalShiftF
    rw [norm_div]
    have hM' : M*exp (-(b-r)*log x/2)≤M := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hD hM.le)
    exact div_le_div₀ hM.le (hn.trans hM') hT hden
  have hV : ‖V a‖≤M*D/a*(2*T) := by
    unfold V
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=M*D/a) ?_).trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
    intro t ht
    have ht' : t∈Icc (-T) T := Ioc_subset_Icc_self (by rwa [uIoc_of_le hs₀] at ht)
    have hden : a≤‖smoothPerronLine a t‖ := by
      -- The real part equals the fixed abscissa.
      simpa only [normalShift_re] using Complex.re_le_norm (smoothPerronLine a t)
    unfold F normalShiftF
    rw [norm_div]
    exact div_le_div₀ (mul_nonneg hM.le (exp_pos _).le) (hNum a ⟨le_rfl,hab⟩ t ht') ha hden
  have hRect := normalShift_rectangle (x:=x) (y:=y) (T:=T) χ ha hab
  change E (-T)-E T+Complex.I • V b-Complex.I • V a=0 at hRect
  rw [smul_eq_mul,smul_eq_mul] at hRect
  have he₀ : V b-V a=(E T-E (-T))/Complex.I :=
    (eq_div_iff Complex.I_ne_zero).mpr (by linear_combination hRect)
  have he : V b=V a+(E T-E (-T))/Complex.I := by linear_combination he₀
  have hvb : ‖V b‖≤M*D/a*(2*T)+2*(M/T*(b-a)) := by
    rw [he]
    calc
      _ ≤ ‖V a‖+‖(E T-E (-T))/Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_div,Complex.norm_I,div_one]
        apply add_le_add hV
        refine (norm_sub_le _ _).trans ?_
        have hL := hH (-T) ⟨le_rfl,hs₀⟩ (by rw [abs_neg,abs_of_pos hT])
        have hR := hH T ⟨hs₀,le_rfl⟩ (abs_of_pos hT)
        linarith
  unfold smoothCharacterContour
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs₀]
  change ‖(2*(π:ℂ))⁻¹*V b‖≤_
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    show ‖(2:ℂ)‖=2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hvb (by positivity)).trans_eq ?_
  change _ = M/π*(T/a*D+(b-a)/T)
  field_simp

end
end Patience.Sharp
