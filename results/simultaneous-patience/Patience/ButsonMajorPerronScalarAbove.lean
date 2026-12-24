module
public import Patience.ButsonMajorPerronResidue

/-! # Above-cutoff half of the inverse-height scalar Perron estimate -/

@[expose] public section
namespace Patience.Sharp
open Set Real MeasureTheory
open scoped Interval
noncomputable section

private def F (u : ℝ) (s : ℂ) : ℂ := Complex.exp (s*(u:ℂ))/s

private theorem inv_line (a t : ℝ) : -smoothPerronLine a t = smoothPerronLine (-a) (-t) := by
  simp [smoothPerronLine]
  ring

private theorem F_neg (u : ℝ) (s : ℂ) : F u (-s) = -F (-u) s := by
  unfold F
  push_cast
  rw [neg_mul, mul_neg, div_neg]

private theorem horizontal {a u T : ℝ} (ha : 0<a) (hu : 0<u) (hT : T≠0) :
    ‖∫ x in -a..a, F u (smoothPerronLine x T)‖ ≤ exp (a*u)/(|T| * u) := by
  have hab : -a≤a := by linarith
  have hT₀ : 0 < |T| := abs_pos.mpr hT
  have hc : Continuous (fun x : ℝ => exp (x*u)/|T|) := by fun_prop
  have hpoint (x : ℝ) : ‖F u (smoothPerronLine x T)‖ ≤ exp (x*u)/|T| := by
    have hre : (smoothPerronLine x T).re = x := by
      simp [smoothPerronLine,Complex.add_re,Complex.mul_re]
    have him : (smoothPerronLine x T).im = T := by
      simp [smoothPerronLine,Complex.add_im,Complex.mul_im]
    unfold F
    rw [norm_div,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,hre]
    apply div_le_div_of_nonneg_left (exp_pos _).le hT₀
    simpa only [him] using Complex.abs_im_le_norm (smoothPerronLine x T)
  calc
    _ ≤ ∫ x in -a..a, exp (x*u)/|T| :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun x _ => hpoint x) (hc.intervalIntegrable _ _)
    _ = ((exp (a*u)-exp (-a*u))/u)/|T| := by
      rw [intervalIntegral.integral_div]
      have h (x : ℝ) : HasDerivAt (fun t : ℝ => exp (t*u)/u) (exp (x*u)) x := by
        have h' := (((hasDerivAt_id x).mul_const u).exp).div_const u
        simpa only [id,one_mul,mul_div_cancel_right₀ _ hu.ne'] using h'
      rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun x => (h x).deriv)
        (fun x _ => (h x).differentiableAt)]
      · ring
      · fun_prop
    _ ≤ _ := by
      rw [div_div,mul_comm u]
      exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) (mul_nonneg hT₀.le hu.le)

/-- The inverse-height scalar estimate above the cutoff (the residue is
one). Together with the right-hand estimate this controls both tails
away from the scalar discontinuity. -/
theorem smoothPerronScalar_above_one {z a T : ℝ} (hz : 1<z) (ha : 0<a) (hT : 0<T) :
    ‖smoothPerronScalar a T z-1‖ ≤ (3/π)*z^a/(T*|log z|) := by
  let u := log z
  have hu : 0<u := log_pos hz
  have hz₀ : 0<z := zero_lt_one.trans hz
  let A := ∫ t in -T..T, F u (smoothPerronLine a t)
  let B := ∫ t in -T..T, F u (smoothPerronLine (-a) t)
  let L := ∫ x in -a..a, F u (smoothPerronLine x (-T))
  let R := ∫ x in -a..a, F u (smoothPerronLine x T)
  let C : ℂ := (2*(π:ℂ))⁻¹
  have H := smoothPerronBoxIntegral_exp_div ha hT u
  change L-R+Complex.I*A-Complex.I*B = 2*(π:ℂ)*Complex.I at H
  have hcoord : C*A-1 = C*B + C*((R-L)/Complex.I) := by
    have hA' : A-(2*(π:ℂ)+B) = (R-L)/Complex.I :=
      (eq_div_iff Complex.I_ne_zero).mpr (by linear_combination H)
    have hA : A = 2*(π:ℂ)+B+(R-L)/Complex.I := by linear_combination hA'
    have hp : (π:ℂ)≠0 := by exact_mod_cast pi_pos.ne'
    have hCpi : C*(2*(π:ℂ))=1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) hp)
    rw [hA]
    calc
      _ = C*(2*(π:ℂ)) + C*B + C*((R-L)/Complex.I) - 1 := by ring
      _ = _ := by rw [hCpi]; ring
  have htcomp : B = -(∫ t in -T..T, F (-u) (smoothPerronLine a t)) := by
    have Hneg (t : ℝ) : F u (smoothPerronLine (-a) t) = -F (-u) (smoothPerronLine a (-t)) := by
      rw [← show -smoothPerronLine a (-t) = smoothPerronLine (-a) t by rw [inv_line,neg_neg],F_neg]
    unfold B
    simp_rw [Hneg]
    rw [intervalIntegral.integral_neg]
    congr 1
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
      (f:=fun t => F (-u) (smoothPerronLine a t)) (a:= -T) (b:=T))
  have hsB : C*B = -smoothPerronScalar a T z⁻¹ := by
    rw [htcomp,smoothPerronScalar,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -T≤T by linarith),log_inv]
    unfold F C u
    ring
  have hsA : C*A = smoothPerronScalar a T z := by
    rw [smoothPerronScalar,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -T≤T by linarith)]
    rfl
  have hnC : ‖C‖ = (2*π)⁻¹ := by
    unfold C
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
    norm_num
  let E := exp (a*u) / (T*u)
  have hL : ‖L‖ ≤ E := by
    simpa only [L,E,abs_neg,abs_of_pos hT] using horizontal ha hu (neg_ne_zero.mpr hT.ne')
  have hR : ‖R‖ ≤ E := by
    simpa only [R,E,abs_of_pos hT] using horizontal ha hu hT.ne'
  have hB : ‖C*B‖ ≤ (2/π)*E := by
    rw [hsB,norm_neg]
    have Hbelow := smoothPerronScalar_below_one (inv_pos.mpr hz₀) ((inv_lt_one₀ hz₀).mpr hz) ha hT
    apply Hbelow.trans
    rw [log_inv,abs_neg,abs_of_pos hu]
    have hrpow : (z⁻¹)^a ≤ exp (a*u) := by
      rw [rpow_def_of_pos (inv_pos.mpr hz₀),log_inv]
      apply exp_le_exp.mpr
      change -u*a ≤ a*u
      nlinarith [mul_nonneg ha.le hu.le]
    unfold E
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow (by positivity)) (by positivity)
  have hrest : ‖C*((R-L)/Complex.I)‖ ≤ E/π := by
    rw [norm_mul,hnC,norm_div,Complex.norm_I,div_one]
    calc
      _ ≤ (2*π)⁻¹*(‖R‖+‖L‖) := mul_le_mul_of_nonneg_left (norm_sub_le R L) (by positivity)
      _ ≤ (2*π)⁻¹*(2*E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  rw [← hsA,hcoord]
  refine (norm_add_le _ _).trans ((add_le_add hB hrest).trans_eq ?_)
  unfold E
  rw [abs_of_pos hu,rpow_def_of_pos hz₀,mul_comm (log z)]
  ring

end
end Patience.Sharp
