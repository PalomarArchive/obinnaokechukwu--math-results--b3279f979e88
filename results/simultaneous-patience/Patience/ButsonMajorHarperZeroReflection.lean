module
public import Patience.ButsonMajorHarperFunctionalLog

/-! # Exact multiplicity reflection for the ordinary primitive L-function

On 0<Re s<1 both Gamma factors are analytic and nonzero. The
completed functional equation hence preserves the true order of a
zero under s → 1−s and χ → χ⁻¹. No density estimate. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Set
open scoped Topology
noncomputable section

private theorem harper_gamma_pos {m : ℕ} (χ : DirichletCharacter ℂ m) {w : ℂ}
    (hw : 0<w.re) : χ.gammaFactor w≠0 := by
  intro h
  rcases χ.even_or_odd with he | ho
  · obtain ⟨n,hn⟩ := (χ.gammaFactor_eq_zero_iff_of_even he).mp h
    have H := congrArg Complex.re hn
    simp [Complex.mul_re] at H
    nlinarith [show (0:ℝ)≤n by positivity]
  · obtain ⟨n,hn⟩ := (χ.gammaFactor_eq_zero_iff_of_odd ho).mp h
    have H := congrArg Complex.re hn
    simp [Complex.mul_re] at H
    nlinarith [show (0:ℝ)≤n by positivity]

private theorem harper_GammaR_analytic_pos {w : ℂ} (hw : 0<w.re) :
    AnalyticAt ℂ Gammaℝ w := by
  let U := {z : ℂ | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticAt (s:=U) _ (hU.mem_nhds hw)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun s : ℂ => (Real.pi:ℂ)^(-s/2)*Gamma (s/2)) z
  apply DifferentiableAt.mul
  · exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => -s/2) z).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · have h : ∀ n : ℕ, z/2≠-(n:ℂ) := by
      intro n hn
      have H := congrArg Complex.re hn
      have hz₀ : 0<z.re := hz
      simp [Complex.div_ofNat_re] at H
      nlinarith [show (0:ℝ)≤n by positivity]
    exact (Complex.differentiableAt_Gamma _ h).comp z (by fun_prop)

private theorem harper_gamma_analytic_pos {m : ℕ} (χ : DirichletCharacter ℂ m)
    {w : ℂ} (hw : 0<w.re) : AnalyticAt ℂ χ.gammaFactor w := by
  rcases χ.even_or_odd with he | ho
  · exact (harper_GammaR_analytic_pos hw).congr
      (Filter.Eventually.of_forall fun z => (he.gammaFactor_def z).symm)
  · have H : 0<(w+1).re := by simp; linarith
    let g (z : ℂ) := z+1
    have hG : AnalyticAt ℂ Gammaℝ (g w) := harper_GammaR_analytic_pos H
    exact (hG.comp (show AnalyticAt ℂ g w by unfold g; fun_prop)).congr
      (Filter.Eventually.of_forall fun z => (ho.gammaFactor_def z).symm)

private theorem harper_completed_order_eq {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ≠1) {w : ℂ} (hw : 0<w.re) :
    analyticOrderAt χ.completedLFunction w=analyticOrderAt χ.LFunction w := by
  have hA := harper_gamma_analytic_pos χ hw
  have hN := harper_gamma_pos χ hw
  have hL := (χ.differentiable_LFunction hχ).analyticAt w
  have hEq : χ.completedLFunction =ᶠ[𝓝 w] (fun z => χ.LFunction z*χ.gammaFactor z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    rw [χ.LFunction_eq_completed_div_gammaFactor z
      (Or.inl (by intro h; simp [h] at hz)),div_mul_cancel₀ _ (harper_gamma_pos χ hz)]
  rw [analyticOrderAt_congr hEq]
  change analyticOrderAt (χ.LFunction*χ.gammaFactor) w=analyticOrderAt χ.LFunction w
  rw [analyticOrderAt_mul hL hA,hA.analyticOrderAt_eq_zero.mpr hN,add_zero]

/-- The exact ordinary zero multiplicity is invariant under the
primitive functional-equation reflection in the open critical strip. -/
theorem smoothHarper_primitive_order_reflection {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1)
    {w : ℂ} (h₀ : 0<w.re) (h₁ : w.re<1) :
    analyticOrderAt χ.LFunction (1-w)=analyticOrderAt (χ⁻¹).LFunction w := by
  have hχi : χ⁻¹≠1 := by simpa using hχ
  have hLeft : 0<(1-w).re := by simp; linarith
  rw [← harper_completed_order_eq χ hχ hLeft,← harper_completed_order_eq _ hχi h₀]
  let f := χ.completedLFunction
  let g (z : ℂ) := 1-z
  let D (z : ℂ) := (m:ℂ)^(z-1/2)*χ.rootNumber
  let F := (χ⁻¹).completedLFunction
  have hm : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
  have hD : AnalyticAt ℂ D w := by
    unfold D
    have H : Differentiable ℂ (fun z : ℂ => z-1/2) := by fun_prop
    exact ((H.const_cpow (Or.inl hm)).analyticAt w).mul analyticAt_const
  have hDn : D w≠0 := mul_ne_zero
    (fun E => hm ((Complex.cpow_eq_zero_iff ..).mp E).1) (DirichletCharacter.rootNumber_ne_zero hp)
  have hF := (DirichletCharacter.differentiable_completedLFunction hχi).analyticAt w
  have hg : AnalyticAt ℂ g w := by unfold g; fun_prop
  have hdg : deriv g w≠0 := by unfold g; rw [deriv_const_sub_id]; norm_num
  change analyticOrderAt f (g w)=analyticOrderAt F w
  have hFE : f ∘ g=D*F := funext hp.completedLFunction_one_sub
  calc
    _ = analyticOrderAt (f ∘ g) w := (analyticOrderAt_comp_of_deriv_ne_zero (f:=f) hg hdg).symm
    _ = analyticOrderAt (D*F) w := by rw [hFE]
    _ = _ := by rw [analyticOrderAt_mul hD (show AnalyticAt ℂ F w from hF),
      hD.analyticOrderAt_eq_zero.mpr hDn,zero_add]

end
end Patience.Sharp
