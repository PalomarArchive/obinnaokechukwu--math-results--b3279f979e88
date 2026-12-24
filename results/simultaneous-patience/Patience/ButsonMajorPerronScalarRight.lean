module
public import Patience.ButsonMajorPerronContour
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The pole-free half of the scalar truncated Perron estimate

Hildebrand–Tenenbaum, proof of Lemma 10, equation (4.5). For a scalar
ratio below one the contour closes to the right, entirely away from
the pole. This file controls the inverse-height error in that case. -/

@[expose] public section
namespace Patience.Sharp
open Set Real MeasureTheory
open scoped Interval
noncomputable section

private theorem perronLine_re (a t : ℝ) : (smoothPerronLine a t).re = a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem perronLine_im (a t : ℝ) : (smoothPerronLine a t).im = t := by
  simp [smoothPerronLine,Complex.add_im,Complex.mul_im]

private def scalarIntegrand (u : ℝ) (s : ℂ) := Complex.exp (s*(u:ℂ))/s

private theorem scalarIntegrand_norm (u : ℝ) (s : ℂ) :
    ‖scalarIntegrand u s‖ = exp (s.re*u)/‖s‖ := by
  simp [scalarIntegrand,Complex.norm_exp,Complex.mul_re]

private theorem scalarIntegrand_contDiffAt {u : ℝ} {s : ℂ} (hs : s≠0) :
    DifferentiableAt ℂ (scalarIntegrand u) s := by
  unfold scalarIntegrand
  exact ((differentiableAt_id.mul_const _).cexp).div differentiableAt_id hs

private theorem perronRectangle {a b T u : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, scalarIntegrand u (smoothPerronLine x (-T))) -
    (∫ x in a..b, scalarIntegrand u (smoothPerronLine x T)) +
    Complex.I • (∫ t in -T..T, scalarIntegrand u (smoothPerronLine b t)) -
    Complex.I • (∫ t in -T..T, scalarIntegrand u (smoothPerronLine a t)) = 0 := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (scalarIntegrand u) (smoothPerronLine a (-T)) (smoothPerronLine b T)
  rw [perronLine_re,perronLine_re,perronLine_im,perronLine_im] at H
  apply H
  intro s hs
  apply (scalarIntegrand_contDiffAt ?_).differentiableWithinAt
  have hs' : s.re∈uIcc a b := hs.1
  have hsr : a≤s.re := (by simpa only [uIcc_of_le hab] using hs' : s.re∈Icc a b).1
  intro he
  have hz : s.re=0 := by rw [he,Complex.zero_re]
  linarith

private theorem perron_horizontal_norm {a b u T : ℝ} (hab : a≤b) (hu : u<0) (hT : T≠0) :
    ‖∫ x in a..b, scalarIntegrand u (smoothPerronLine x T)‖ ≤
      exp (a*u)/(|T| * (-u)) := by
  have hT₀ : 0 < |T| := abs_pos.mpr hT
  have hcont : Continuous (fun x : ℝ => scalarIntegrand u (smoothPerronLine x T)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hz : smoothPerronLine x T≠0 := by
      intro h
      exact hT (by simpa only [perronLine_im,Complex.zero_im] using congrArg Complex.im h)
    have hp : Continuous (fun x : ℝ => smoothPerronLine x T) := by unfold smoothPerronLine; fun_prop
    have H := (scalarIntegrand_contDiffAt (u:=u) hz).continuousAt
    exact ContinuousAt.comp (f := fun x : ℝ => smoothPerronLine x T) (x := x) H hp.continuousAt
  have hc : Continuous (fun x : ℝ => exp (x*u)/|T|) := by fun_prop
  have hpoint (x : ℝ) (_hx : x∈Icc a b) :
      ‖scalarIntegrand u (smoothPerronLine x T)‖ ≤ exp (x*u)/|T| := by
    rw [scalarIntegrand_norm,perronLine_re]
    apply div_le_div_of_nonneg_left (exp_pos _).le hT₀
    simpa only [perronLine_im] using Complex.abs_im_le_norm (smoothPerronLine x T)
  calc
    _ ≤ ∫ x in a..b, exp (x*u)/|T| :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun x hx => hpoint x (Ioc_subset_Icc_self hx)) (hc.intervalIntegrable a b)
    _ = ((exp (b*u)-exp (a*u))/u)/|T| := by
      rw [intervalIntegral.integral_div]
      have h (x : ℝ) : HasDerivAt (fun t : ℝ => exp (t*u)/u) (exp (x*u)) x := by
        have h' := (((hasDerivAt_id x).mul_const u).exp).div_const u
        convert h' using 1
        · rfl
        · have h0 : u≠0 := hu.ne
          field_simp
          simp [id,mul_comm]
      rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun x => (h x).deriv)
        (fun x _ => (h x).differentiableAt)]
      · ring
      · fun_prop
    _ ≤ _ := by
      have huv : 0< -u := by linarith
      have hm : ((exp (b*u)-exp (a*u))/u)/|T| =
          (exp (a*u)-exp (b*u))/(|T| * (-u)) := by field_simp; ring
      rw [hm]
      exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) (mul_nonneg hT₀.le huv.le)

/-- The quantitative inverse-height half of the scalar estimate when
0<z<1. The scalar indicator is zero on this side of the cutoff. -/
theorem smoothPerronScalar_below_one {z a T : ℝ} (hz : 0<z) (hz₁ : z<1)
    (ha : 0<a) (hT : 0<T) :
    ‖smoothPerronScalar a T z‖ ≤
      (2/π)*z^a/(T*|log z|) := by
  let u := log z
  let b := a+T
  have hu : u<0 := log_neg hz hz₁
  have hab : a≤b := by dsimp [b]; linarith
  have hb : 0<b := ha.trans_le hab
  have H := perronRectangle (u:=u) (T:=T) ha hab
  let L := ∫ t in -T..T, scalarIntegrand u (smoothPerronLine a t)
  let R := ∫ t in -T..T, scalarIntegrand u (smoothPerronLine b t)
  let D := ∫ x in a..b, scalarIntegrand u (smoothPerronLine x (-T))
  let U := ∫ x in a..b, scalarIntegrand u (smoothPerronLine x T)
  have he : L = R+(D-U)/Complex.I := by
    change D-U + Complex.I • R - Complex.I • L = 0 at H
    rw [smul_eq_mul,smul_eq_mul] at H
    have h' : L-R = (D-U)/Complex.I := (eq_div_iff Complex.I_ne_zero).mpr (by linear_combination -H)
    linear_combination h'
  have hHorizN : ‖D‖≤exp (a*u)/(T*(-u)) := by
    simpa only [D,abs_neg,abs_of_pos hT] using perron_horizontal_norm hab hu (neg_ne_zero.mpr hT.ne')
  have hHorizP : ‖U‖≤exp (a*u)/(T*(-u)) := by
    simpa only [U,abs_of_pos hT] using perron_horizontal_norm hab hu hT.ne'
  have hR : ‖R‖≤(exp (b*u)/b)* (2*T) := by
    have hbound (t : ℝ) (_ : t∈uIoc (-T) T) :
        ‖scalarIntegrand u (smoothPerronLine b t)‖≤exp (b*u)/b := by
      rw [scalarIntegrand_norm,perronLine_re]
      apply div_le_div_of_nonneg_left (exp_pos _).le hb
      simpa only [perronLine_re] using Complex.re_le_norm (smoothPerronLine b t)
    unfold R
    calc
      _ ≤ exp (b*u)/b*|T- -T| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = _ := by rw [abs_of_nonneg (by linarith)]; ring
  have hR' : ‖R‖≤2*exp (a*u)/(T*(-u)) := by
    have hTb : T≤b := by dsimp [b]; linarith
    have hx : 0<T*(-u) := mul_pos hT (neg_pos.mpr hu)
    have hExp : exp (b*u) ≤ exp (a*u)/(T*(-u)) := by
      have hExp' := (Real.add_one_le_exp (T*(-u)))
      have hP : T*(-u) ≤ exp (T*(-u)) := by linarith
      have hE : exp (b*u) = exp (a*u)*(exp (T*(-u)))⁻¹ := by
        rw [← exp_neg,← exp_add]
        congr 1
        unfold b
        ring
      rw [hE,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hx hP) (exp_pos _).le
    exact hR.trans (by
      calc
        _ ≤ 2*exp (b*u) := by
          have hTb' := mul_le_mul_of_nonneg_left ((div_le_one hb).mpr hTb) (exp_pos (b*u)).le
          calc
            _ = 2*(exp (b*u)*(T/b)) := by ring
            _ ≤ _ := by linarith
        _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hL : ‖L‖≤4*exp (a*u)/(T*(-u)) := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,Complex.norm_I,div_one]
    calc
      _ ≤ ‖R‖ + (‖D‖+‖U‖) := add_le_add_right (norm_sub_le D U) _
      _ ≤ 2*exp (a*u)/(T*(-u)) + (exp (a*u)/(T*(-u))+exp (a*u)/(T*(-u))) :=
        add_le_add hR' (add_le_add hHorizN hHorizP)
      _ = _ := by ring
  unfold smoothPerronScalar
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T≤T)]
  change ‖(2*(π:ℂ))⁻¹*L‖≤_
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  have h₂ : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h₂]
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq ?_
  rw [rpow_def_of_pos hz,mul_comm (log z),← show u=log z from rfl,abs_of_neg hu]
  ring

end
end Patience.Sharp
