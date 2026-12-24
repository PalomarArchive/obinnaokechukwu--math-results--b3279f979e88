module
public import Patience.ButsonMinorPointCharacterExceptionalRectangle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Geometric simple-pole residue on the Perron rectangle

The bottom, right and top edges have the principal logarithm as
an antiderivative. The left edge uses the logarithm of the negative
argument. The two branch changes contribute precisely `2πi`. -/

@[expose] public section
namespace Patience.Sharp
open Complex Set
noncomputable section

private theorem affine_inv_integral {a b : ℝ} (v c : ℂ)
    (h : ∀ x∈uIcc a b, (x:ℂ)*v+c∈slitPlane) :
    (∫ x in a..b, ((x:ℂ)*v+c)⁻¹*v) = log ((b:ℂ)*v+c)-log ((a:ℂ)*v+c) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hAffine := ((hasDerivAt_id (x:ℂ)).mul_const v).add_const c
    simpa only [id,one_mul,Function.comp_apply] using
      ((Complex.hasDerivAt_log (h x hx)).comp (x:ℂ) hAffine).comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.inv₀
    · exact ((continuous_ofReal.mul continuous_const).add continuous_const).continuousOn
    · exact fun x hx => slitPlane_ne_zero (h x hx)

private theorem log_neg_above {z : ℂ} (hz : 0<z.im) :
    log (-z) = log z-(Real.pi:ℂ)*I := by
  apply Complex.ext <;>
    simp [Complex.log_re,Complex.log_im,arg_neg_eq_arg_sub_pi_of_im_pos hz]

private theorem log_neg_below {z : ℂ} (hz : z.im<0) :
    log (-z) = log z+(Real.pi:ℂ)*I := by
  apply Complex.ext <;>
    simp [Complex.log_re,Complex.log_im,arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- The inverse of the displacement from any strictly interior point
has counterclockwise boundary integral `2πi` on the literal four sides. -/
theorem smoothCharacterPerronRectangle_inverse_integral {l r T : ℝ} {w : ℂ}
    (hl : l<w.re) (hr : w.re<r) (hb : -T<w.im) (ht : w.im<T) :
    smoothCharacterPerronRectangleIntegral (fun z => (z-w)⁻¹) l r T =
      (2:ℂ)*(Real.pi:ℂ)*I := by
  let z (a t : ℝ) : ℂ := (a:ℂ)+(t:ℂ)*I-w
  have hi (a t : ℝ) : (z a t).im=t-w.im := by simp [z]
  have hRe (a t : ℝ) : (z a t).re=a-w.re := by simp [z]
  have hH (b : ℝ) (hb : b≠w.im) :
      (∫ s in l..r, (z s b)⁻¹) = log (z r b)-log (z l b) := by
    have hs (s : ℝ) (_ : s∈uIcc l r) : (s:ℂ)*1+((b:ℂ)*I-w)∈slitPlane := by
      right
      simpa using sub_ne_zero.mpr hb
    simpa only [mul_one,z,add_sub_assoc] using affine_inv_integral 1 ((b:ℂ)*I-w) hs
  have hR :
      I*(∫ t in -T..T, (z r t)⁻¹) = log (z r T)-log (z r (-T)) := by
    have hz (t : ℝ) : (t:ℂ)*I+((r:ℂ)-w)=z r t := by dsimp only [z]; ring
    have hs (t : ℝ) (_ : t∈uIcc (-T) T) : (t:ℂ)*I+((r:ℂ)-w)∈slitPlane := by
      rw [hz]
      exact Or.inl (by rw [hRe]; linarith)
    have h := affine_inv_integral I ((r:ℂ)-w) hs
    simp only [hz,intervalIntegral.integral_mul_const] at h
    rw [mul_comm I]
    exact h
  have hL :
      I*(∫ t in -T..T, (z l t)⁻¹) = log (-z l T)-log (-z l (-T)) := by
    have hz (t : ℝ) : (t:ℂ)*(-I)+(w-(l:ℂ))= -z l t := by dsimp only [z]; ring
    have hs (t : ℝ) (_ : t∈uIcc (-T) T) : (t:ℂ)*(-I)+(w-(l:ℂ))∈slitPlane := by
      rw [hz]
      exact Or.inl (by rw [neg_re,hRe]; linarith)
    have h := affine_inv_integral (-I) (w-(l:ℂ)) hs
    simp only [hz,inv_neg,neg_mul_neg,intervalIntegral.integral_mul_const] at h
    rw [mul_comm I]
    exact h
  have hAbove : 0<(z l T).im := by rw [hi]; linarith
  have hBelow : (z l (-T)).im<0 := by rw [hi]; linarith
  unfold smoothCharacterPerronRectangleIntegral
  change (∫ s in l..r, (z s (-T))⁻¹) - (∫ s in l..r, (z s T)⁻¹) +
    I*(∫ t in -T..T, (z r t)⁻¹) - I*(∫ t in -T..T, (z l t)⁻¹) = _
  rw [hH (-T) hb.ne,hH T ht.ne',hR,hL,log_neg_above hAbove,log_neg_below hBelow]
  ring

/-- The contour residue term for an arbitrary scalar numerator. This is
the exact constant-times-simple-pole shape in the shifted Perron proof. -/
theorem smoothCharacterPerronRectangle_simple_pole_integral {l r T : ℝ} {w : ℂ}
    (hl : l<w.re) (hr : w.re<r) (hb : -T<w.im) (ht : w.im<T) (c : ℂ) :
    smoothCharacterPerronRectangleIntegral (fun z => c/(z-w)) l r T =
      (2:ℂ)*(Real.pi:ℂ)*I*c := by
  calc
    _ = c*smoothCharacterPerronRectangleIntegral (fun z => (z-w)⁻¹) l r T := by
      simp only [smoothCharacterPerronRectangleIntegral,div_eq_mul_inv,
        intervalIntegral.integral_const_mul]
      ring
    _ = _ := by rw [smoothCharacterPerronRectangle_inverse_integral hl hr hb ht]; ring

end
end Patience.Sharp
end
