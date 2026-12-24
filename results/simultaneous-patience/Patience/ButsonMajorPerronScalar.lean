module
public import Patience.ButsonMajorPerronScalarAbove
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The complete scalar truncated Perron kernel inequality -/

@[expose] public section
namespace Patience.Sharp
open Set Real MeasureTheory
open scoped Interval
noncomputable section

private theorem scalar_at_one_exact {a T : ℝ} (ha : 0<a) (hT : 0≤T) :
    smoothPerronScalar a T 1 = ((arctan (T/a)/π : ℝ):ℂ) := by
  let g (t : ℝ) := (smoothPerronLine a t)⁻¹
  have hne (t : ℝ) : smoothPerronLine a t≠0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [smoothPerronLine,Complex.add_re,Complex.mul_re] at h'
    exact ha.ne' h'
  have hg : Continuous g :=
    (by unfold smoothPerronLine; fun_prop : Continuous (smoothPerronLine a)).inv₀ hne
  have hneg : (∫ t in -T..T, g (-t)) = ∫ t in -T..T, g t := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have hpoint (t : ℝ) : g t+g (-t) = (2:ℂ)*(↑(a/(a^2+t^2)):ℂ) := by
    have h₁ := hne t
    have h₂ := hne (-t)
    have h₃ : (0:ℂ)≠(a:ℂ)^2+(t:ℂ)^2 := by
      exact_mod_cast (show (0:ℝ)≠a^2+t^2 by positivity)
    unfold g smoothPerronLine at *
    push_cast at *
    simp only [neg_mul, ← sub_eq_add_neg] at h₂ ⊢
    field_simp [h₁,h₂,Ne.symm h₃]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hJ : (∫ t in -T..T, g t) = ((2*arctan (T/a):ℝ):ℂ) := by
    have h := intervalIntegral.integral_add (hg.intervalIntegrable (μ:=volume) (-T) T)
      ((hg.comp continuous_neg).intervalIntegrable (-T) T)
    change (∫ t in -T..T, g t + g (-t)) = _ at h
    simp_rw [hpoint] at h
    simp only [Function.comp_def] at h
    rw [hneg,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq,neg_div,arctan_neg,sub_neg_eq_add,← two_mul] at h
    linear_combination (-1/2:ℂ)*h
  unfold smoothPerronScalar
  rw [log_one,Complex.ofReal_zero]
  simp only [mul_zero,Complex.exp_zero,one_div]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T≤T)]
  change (2*(π:ℂ))⁻¹*(∫ t in -T..T, g t) = _
  rw [hJ,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp : (π:ℂ)≠0 := by exact_mod_cast pi_pos.ne'
  field_simp

private theorem scalar_difference_at_one {z a T : ℝ} (hz : 0<z) (ha : 0<a) (hT : 0≤T) :
    ‖smoothPerronScalar a T z - ((z^a:ℝ):ℂ)*smoothPerronScalar a T 1‖ ≤
      z^a*(T*|log z|)/π := by
  let u := log z
  let F (t : ℝ) := Complex.exp (smoothPerronLine a t*(u:ℂ))/smoothPerronLine a t
  let G (t : ℝ) := ((z^a:ℝ):ℂ)/smoothPerronLine a t
  have hne (t : ℝ) : smoothPerronLine a t≠0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [smoothPerronLine,Complex.add_re,Complex.mul_re] at h'
    exact ha.ne' h'
  have hLine : Continuous (smoothPerronLine a) := by unfold smoothPerronLine; fun_prop
  have hF : Continuous F := (by fun_prop : Continuous (fun t => Complex.exp (smoothPerronLine a t*(u:ℂ)))).div hLine hne
  have hG : Continuous G := continuous_const.div hLine hne
  have hpoint (t : ℝ) : ‖F t-G t‖ ≤ z^a*|u| := by
    have hphase : Complex.exp (smoothPerronLine a t*(u:ℂ)) =
        ((z^a:ℝ):ℂ)*Complex.exp (Complex.I*((t*u:ℝ):ℂ)) := by
      rw [rpow_def_of_pos hz,Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      unfold smoothPerronLine u
      push_cast
      ring
    unfold F G
    rw [hphase,← sub_div,← mul_sub_one, norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg hz.le _)]
    have him : (smoothPerronLine a t).im=t := by
      simp [smoothPerronLine,Complex.add_im,Complex.mul_im]
    have hh : |t| ≤ ‖smoothPerronLine a t‖ := by
      simpa only [him] using Complex.abs_im_le_norm (smoothPerronLine a t)
    have he : ‖Complex.exp (Complex.I*((t*u:ℝ):ℂ))-1‖ ≤ |t*u| := Real.norm_exp_I_mul_ofReal_sub_one_le
    apply (div_le_iff₀ (norm_pos_iff.mpr (hne t))).mpr
    rw [abs_mul] at he
    calc
      _ ≤ z^a*(|t| * |u|) := mul_le_mul_of_nonneg_left he (rpow_nonneg hz.le _)
      _ ≤ z^a*|u| *‖smoothPerronLine a t‖ := by
        rw [show z^a*(|t| * |u|) = (z^a*|u|)*|t| by ring]
        exact mul_le_mul_of_nonneg_left hh (mul_nonneg (rpow_nonneg hz.le _) (abs_nonneg _))
  have hC : ‖(2*(π:ℂ))⁻¹‖=(2*π)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
    norm_num
  let C : ℂ := (2*(π:ℂ))⁻¹
  have hS : smoothPerronScalar a T z = C*(∫ t in -T..T, F t) := by
    unfold smoothPerronScalar F C u
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T≤T)]
  have hG' : ((z^a:ℝ):ℂ)*smoothPerronScalar a T 1 = C*(∫ t in -T..T, G t) := by
    unfold smoothPerronScalar G C
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T≤T)]
    simp only [log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_eq_mul_inv,one_mul]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hS,hG',← mul_sub,← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    norm_mul,hC]
  calc
    _ ≤ (2*π)⁻¹*(z^a*|u| * |T- -T|) := mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hpoint t)) (by positivity)
    _ = _ := by
      rw [abs_of_nonneg (by linarith : 0≤T- -T)]
      unfold u
      ring

/-- The exact source scalar truncated Perron comparison, including the
ratio-one convention. The source characteristic function is zero at
the discontinuity itself. The error scale is min(1, 1/(T|log z|)),
with value one if the ratio is exactly one. -/
theorem smoothPerronScalar_error {z a T : ℝ} (hz : 0<z) (ha : 0<a) (hT : 0<T) :
    ‖smoothPerronScalar a T z-(if 1<z then 1 else 0 : ℂ)‖ ≤
      2*z^a*(if z=1 then 1 else min 1 (T*|log z|)⁻¹) := by
  have hπ : 2 < π := by linarith [Real.pi_gt_three]
  have hza : 0<z^a := rpow_pos_of_pos hz _
  have hbase : ‖smoothPerronScalar a T 1‖ ≤ 1/2 := by
    rw [scalar_at_one_exact ha hT.le,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (arctan_nonneg.mpr (div_nonneg hT.le ha.le)) pi_pos.le)]
    exact (div_le_iff₀ pi_pos).mpr (by linarith [arctan_lt_pi_div_two (T/a)])
  have step_small (hs : T*|log z|≤1) :
      ‖smoothPerronScalar a T z-(if 1<z then 1 else 0 : ℂ)‖ ≤ 2*z^a := by
    let B : ℂ := ((z^a:ℝ):ℂ)*smoothPerronScalar a T 1
    let I : ℂ := if 1<z then 1 else 0
    have HI : ‖I‖≤z^a := by
      unfold I
      by_cases h : 1<z
      · rw [ite_eq_left h,norm_one]
        exact one_le_rpow h.le ha.le
      · rw [ite_eq_right h,norm_zero]
        exact hza.le
    have hB : ‖B‖≤z^a*(1/2) := by
      unfold B
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hza]
      exact mul_le_mul_of_nonneg_left hbase hza.le
    have h := scalar_difference_at_one hz ha hT.le
    have Hdiff : ‖smoothPerronScalar a T z-B‖ ≤ z^a/2 := by
      exact h.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hza.le)
        pi_pos.le).trans (by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hza.le (by norm_num) hπ.le))
    change ‖smoothPerronScalar a T z-I‖ ≤ _
    rw [show smoothPerronScalar a T z-I=(smoothPerronScalar a T z-B)+(B-I) by ring]
    exact (norm_add_le _ _).trans (by linarith [norm_sub_le B I])
  by_cases he : z=1
  · rw [ite_eq_left he,mul_one]
    apply step_small
    simp [he]
  · rw [ite_eq_right he]
    have hd : 0<T*|log z| := mul_pos hT (abs_pos.mpr (log_ne_zero_of_pos_of_ne_one hz he))
    by_cases hs : T*|log z|≤1
    · rw [min_eq_left ((le_inv_comm₀ zero_lt_one hd).mpr (by simpa using hs)),mul_one]
      exact step_small hs
    · rw [min_eq_right ((inv_le_one₀ hd).mpr (lt_of_not_ge hs).le)]
      rcases lt_or_gt_of_ne he with hl|hh
      · rw [ite_eq_right (not_lt_of_ge hl.le),sub_zero,abs_of_neg (log_neg hz hl)]
        refine (smoothPerronScalar_below_one hz hl ha hT).trans ?_
        have hC : 2/π≤2 := (div_le_iff₀ pi_pos).mpr (by linarith)
        rw [abs_of_neg (log_neg hz hl)]
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hza.le) (mul_nonneg hT.le (neg_nonneg.mpr (log_neg hz hl).le))
      · rw [ite_eq_left hh,← div_eq_mul_inv]
        refine (smoothPerronScalar_above_one hh ha hT).trans ?_
        have hC : 3/π≤2 := (div_le_iff₀ pi_pos).mpr (by linarith)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hza.le) hd.le

/-- Inclusive endpoint form of the same comparison, used by the
inclusive friable count in the source. -/
theorem smoothPerronScalar_error_inclusive {z a T : ℝ} (hz : 0<z) (ha : 0<a) (hT : 0<T) :
    ‖smoothPerronScalar a T z-(if 1≤z then 1 else 0 : ℂ)‖ ≤
      2*z^a*(if z=1 then 1 else min 1 (T*|log z|)⁻¹) := by
  by_cases he : z=1
  · subst z
    simp only [le_refl,ite_true,one_rpow,mul_one]
    have hbase : ‖smoothPerronScalar a T 1‖ ≤ 1/2 := by
      rw [scalar_at_one_exact ha hT.le,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (arctan_nonneg.mpr (div_nonneg hT.le ha.le)) pi_pos.le)]
      exact (div_le_iff₀ pi_pos).mpr (by linarith [arctan_lt_pi_div_two (T/a)])
    linarith [norm_sub_le (smoothPerronScalar a T 1) 1, norm_one (α:=ℂ)]
  · have H : 1≤z ↔ 1<z := ⟨fun h => lt_of_le_of_ne h (Ne.symm he),le_of_lt⟩
    simpa only [H] using smoothPerronScalar_error hz ha hT

end
end Patience.Sharp
