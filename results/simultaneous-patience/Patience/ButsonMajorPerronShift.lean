module
public import Patience.ButsonMajorPerronShiftBounds
public import Patience.ButsonMinorPointVarianceBridge
public import Patience.ButsonMajorPerronDamping
public import Patience.ButsonMajorPerronContour
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The actual short Perron contour shift in Drappeau–Shao (4.20) -/

@[expose] public section
namespace Patience.Sharp
open Real MeasureTheory Set
open scoped Interval
noncomputable section

private theorem shift_line_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem shift_line_im (a t : ℝ) : (smoothPerronLine a t).im=t := by
  simp [smoothPerronLine,Complex.add_im,Complex.mul_im]

private def shiftIntegrand (x y : ℝ) (z : ℂ) :=
  Complex.exp (z*(log x:ℂ))*smoothPerronEuler y z/z

private theorem shiftIntegrand_differentiable {x y : ℝ} {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (shiftIntegrand x y) z := by
  have hz₀ : z≠0 := by intro h; simp [h] at hz
  unfold shiftIntegrand
  refine (DifferentiableAt.mul ?_ ?_).div differentiableAt_id hz₀
  · exact (differentiableAt_id.mul_const _).cexp
  · unfold smoothPerronEuler
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hD : DifferentiableAt ℂ (fun s => 1-smoothPerronGeo p s) z := by
      unfold smoothPerronGeo
      fun_prop
    apply hD.inv
    intro h
    have H := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1 hz
    rw [← sub_eq_zero.mp h,norm_one] at H
    exact (lt_irrefl _) H

private theorem shift_rectangle {x y a b H : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ r in a..b, shiftIntegrand x y (smoothPerronLine r (-H))) -
    (∫ r in a..b, shiftIntegrand x y (smoothPerronLine r H)) +
    Complex.I • (∫ t in -H..H, shiftIntegrand x y (smoothPerronLine b t)) -
    Complex.I • (∫ t in -H..H, shiftIntegrand x y (smoothPerronLine a t)) = 0 := by
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (shiftIntegrand x y) (smoothPerronLine a (-H)) (smoothPerronLine b H)
  rw [shift_line_re,shift_line_re,shift_line_im,shift_line_im] at hh
  apply hh
  intro z hz
  have h := hz.1
  rw [uIcc_of_le hab] at h
  exact (shiftIntegrand_differentiable (ha.trans_le h.1)).differentiableWithinAt

/-- Literal finite saddle contour shift with the two horizontal edges
bounded by central damping at (pm1/log y). This is (4.20) before
the source absorbs the exponentially small error. -/
theorem smoothPerronContour_shift_to_anchor {t x y l : ℝ}
    (ht : 1<t) (htx : t≤x) (hy : 2≤y) (hl : 0<l) (ha : l≤smoothSaddle x y) :
    let a := smoothSaddle x y
    let b := smoothSaddle t y
    let H := (log y)⁻¹
    let c := 2/π^2/(1+(1-(2:ℝ)^(-l))⁻¹^2)
    ‖smoothPerronContour t y b H-smoothPerronContour t y a H‖ ≤
      (b-a)/(π*a)*(t^a*friableRealZeta y a)*
        exp (-c*H^2*smoothPerronRealVariance y b) := by
  dsimp only
  let a := smoothSaddle x y
  let b := smoothSaddle t y
  let H := (log y)⁻¹
  let c := 2/π^2/(1+(1-(2:ℝ)^(-l))⁻¹^2)
  let M := t^a*friableRealZeta y a
  let D := exp (-c*H^2*smoothPerronRealVariance y b)
  have ha₀ : 0<a := hl.trans_le ha
  have hab : a≤b := smoothSaddle_antitone_first ht htx hy
  have hL : 0<log y := log_pos (by linarith)
  have hH : 0<H := inv_pos.mpr hL
  have hc : 0≤c := by unfold c; positivity
  have hM : 0<M := mul_pos (rpow_pos_of_pos (zero_lt_one.trans ht) _) (friableRealZeta_pos _ ha₀)
  have hD : 0<D := exp_pos _
  have hbound (v : ℝ) (hv : |v|=H) (r : ℝ) (hr : r∈Icc a b) :
      ‖shiftIntegrand t y (smoothPerronLine r v)‖ ≤ M*D/a := by
    have hlr := ha.trans hr.1
    have hr₀ : 0<r := hl.trans_le hlr
    have hb₀ := ha₀.trans_le hab
    have hτ : |v| * log y≤1 := by rw [hv,show H=(log y)⁻¹ from rfl,inv_mul_cancel₀ hL.ne']
    have hvsq : v^2=H^2 := by rw [← sq_abs v,hv]
    have H1 := smoothPerronEuler_central_damping hl hlr hy hτ
    rw [hvsq] at H1
    have hvar : smoothPerronRealVariance y b≤smoothPerronRealVariance y r := by
      rw [smoothPerronRealVariance_eq_friableSaddleVariance,smoothPerronRealVariance_eq_friableSaddleVariance]
      exact friableSaddleVariance_antitone y hr₀ hb₀ hr.2
    have hD' : exp (-c*H^2*smoothPerronRealVariance y r)≤D := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hvar (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg H))
    have hf : t^r*friableRealZeta y r≤M :=
      friableSaddleNumerator_antitone_to_saddle ht hy ha₀ ⟨le_rfl,hab⟩ hr hr.1
    have hz : a≤‖smoothPerronLine r v‖ := hr.1.trans
      (by simpa only [shift_line_re] using Complex.re_le_norm (smoothPerronLine r v))
    unfold shiftIntegrand
    rw [norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,shift_line_re,mul_comm r,← rpow_def_of_pos (zero_lt_one.trans ht)]
    apply div_le_div₀ (by positivity) _ ha₀ hz
    calc
      _ ≤ t^r*(friableRealZeta y r*exp (-c*H^2*smoothPerronRealVariance y r)) :=
        mul_le_mul_of_nonneg_left H1 (by positivity)
      _ = (t^r*friableRealZeta y r)*exp (-c*H^2*smoothPerronRealVariance y r) := by ring
      _ ≤ M * D := mul_le_mul hf hD' (exp_pos _).le hM.le
  let F (r v : ℝ) := shiftIntegrand t y (smoothPerronLine r v)
  let E (v : ℝ) := ∫ r in a..b, F r v
  let K (r : ℝ) := ∫ v in -H..H, F r v
  have hE (v : ℝ) (hv : |v|=H) : ‖E v‖≤M*D/a*(b-a) := by
    unfold E
    have HH := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C:=M*D/a) (f:=fun r => F r v) (fun r hr =>
        hbound v hv r (by simpa only [uIoc_of_le hab] using Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hr)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using HH
  have hRect := shift_rectangle (x:=t) (y:=y) (H:=H) ha₀ hab
  change E (-H)-E H+Complex.I • K b-Complex.I • K a=0 at hRect
  rw [smul_eq_mul,smul_eq_mul] at hRect
  have he : K b-K a=(E H-E (-H))/Complex.I :=
    (eq_div_iff Complex.I_ne_zero).mpr (by linear_combination hRect)
  have hK : ‖K b-K a‖≤2*(M*D/a*(b-a)) := by
    rw [he,norm_div,Complex.norm_I,div_one]
    calc
      _ ≤ ‖E H‖+‖E (-H)‖ := norm_sub_le _ _
      _ ≤ M*D/a*(b-a)+M*D/a*(b-a) :=
        add_le_add (hE H (abs_of_pos hH)) (hE (-H) (by rw [abs_neg,abs_of_pos hH]))
      _ = _ := by ring
  have hce (r : ℝ) : smoothPerronContour t y r H = (2*(π:ℂ))⁻¹*K r := by
    unfold smoothPerronContour K F shiftIntegrand
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]
  rw [hce,hce,← mul_sub,norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by ring)

end
end Patience.Sharp
