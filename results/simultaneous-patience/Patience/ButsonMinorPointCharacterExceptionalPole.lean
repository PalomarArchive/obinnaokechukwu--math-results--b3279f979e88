module
public import Patience.ButsonMinorPointCharacterExplicitPerron
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual negative simple-pole coefficient in the signed explicit formula

Harper §3.3 p.17 needs the sign of the exceptional real zero term.
The exact local pole coefficient is verified here, without an
unproved global contour shift or an estimate for the other zeros.
-/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology
noncomputable section

/-- A simple zero of the actual continued nonprincipal Dirichlet
L-function contributes coefficient -1 to its negative logarithmic
derivative, in the precise punctured-neighborhood limit. -/
theorem smoothCharacterMangoldtLogDerivative_simple_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) {z : ℂ}
    (hZ : χ.LFunction z=0) (hd : deriv χ.LFunction z≠0) :
    Tendsto (fun s : ℂ => (s-z)*smoothCharacterMangoldtLogDerivative χ s)
      (𝓝[≠] z) (𝓝 (-1:ℂ)) := by
  let f := χ.LFunction
  have hdiff : Differentiable ℂ f := DirichletCharacter.differentiable_LFunction hχ
  have hfc : Continuous (deriv f) := hdiff.deriv.continuous
  have hder : HasDerivAt f (deriv f z) z := (hdiff z).hasDerivAt
  have hS := hder.tendsto_slope
  have hD : Tendsto (deriv f) (𝓝[≠] z) (𝓝 (deriv f z)) :=
    hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := hD.neg.div hS hd
  rw [neg_div,div_self hd] at h
  refine h.congr' ?_
  filter_upwards [] with s
  change -deriv f s/slope f z s=(s-z)*(-deriv f s/f s)
  simp only [slope,smul_eq_mul,vsub_eq_sub,show f z=0 from hZ,sub_zero,div_eq_mul_inv,
    mul_inv_rev,inv_inv]
  ring

/-- The actual coefficient of the signed Perron integrand at a real
simple exceptional zero β is -x^β/β. This is local only. -/
theorem smoothCharacterMangoldtPerron_exceptional_coefficient {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) {x β : ℝ} (hx : 0<x) (hβ : 0<β)
    (hZ : χ.LFunction (β:ℂ)=0) (hd : deriv χ.LFunction (β:ℂ)≠0) :
    Tendsto (fun s : ℂ => (s-(β:ℂ))*
      (Complex.exp (s*(log x:ℂ))*smoothCharacterMangoldtLogDerivative χ s/s))
      (𝓝[≠] (β:ℂ)) (𝓝 (-((x^β/β:ℝ):ℂ))) := by
  have hbn : (β:ℂ)≠0 := by exact_mod_cast hβ.ne'
  have hC : ContinuousAt (fun s : ℂ => Complex.exp (s*(log x:ℂ))/s) (β:ℂ) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*(log x:ℂ)))).continuousAt.div
      continuousAt_id hbn
  have h := (hC.tendsto.mono_left nhdsWithin_le_nhds).mul
    (smoothCharacterMangoldtLogDerivative_simple_zero χ hχ hZ hd)
  have hv : Complex.exp ((β:ℂ)*(log x:ℂ))/(β:ℂ)*(-1) = -((x^β/β:ℝ):ℂ) := by
    rw [rpow_def_of_pos hx,Complex.ofReal_div,Complex.ofReal_exp]
    push_cast
    ring
  change Tendsto _ _ (𝓝 (Complex.exp ((β:ℂ)*(log x:ℂ))/(β:ℂ)*(-1))) at h
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [] with s
  ring

end
end Patience.Sharp
