module
public import Patience.ButsonMajorHarperKernelPoles
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Logarithmic differentiation of the completed functional equation

This is the exact algebraic/analytic identity behind Harper Appendix
A.1's replacement of the left-side L'/L term by its reflected term
and Gamma correction. No uniform bound on that Gamma term is claimed. -/

@[expose] public section
namespace Patience.Sharp
open Complex
noncomputable section

private theorem harper_conductor_logDeriv {m : ℕ} [NeZero m] (w : ℂ) :
    logDeriv (fun z : ℂ => (m:ℂ)^(z-1/2)) w=Complex.log (m:ℂ) := by
  have hm : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
  have hsub : HasDerivAt (fun z : ℂ => z-1/2) 1 w := by
    simpa only [id_eq] using (hasDerivAt_id w).sub_const (1/2:ℂ)
  have hd := hsub.const_cpow (c:=(m:ℂ)) (Or.inl hm)
  have hpow : (m:ℂ)^(w-1/2)≠0 := fun H => hm ((Complex.cpow_eq_zero_iff ..).mp H).1
  rw [logDeriv_apply,hd.deriv]
  change (m:ℂ)^(w-1/2)*Complex.log (m:ℂ)*1/(m:ℂ)^(w-1/2)=_
  rw [mul_one,mul_comm,mul_div_assoc,div_self hpow,mul_one]

/-- Exact differentiation of the primitive completed Dirichlet functional
equation, with the reflected inverse character retained. -/
theorem smoothHarper_completed_logDeriv_reflection {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1)
    (w : ℂ) (hV : (χ⁻¹).completedLFunction w≠0) :
    -logDeriv χ.completedLFunction (1-w) =
      Complex.log (m:ℂ)+logDeriv (χ⁻¹).completedLFunction w := by
  let f := χ.completedLFunction
  let g (z : ℂ) := 1-z
  let p (z : ℂ) := (m:ℂ)^(z-1/2)
  let K := χ.rootNumber
  let H := (χ⁻¹).completedLFunction
  have hχi : χ⁻¹≠1 := by simpa using hχ
  have hf : DifferentiableAt ℂ f (g w) := χ.differentiable_completedLFunction hχ _
  have hH : DifferentiableAt ℂ H w := DirichletCharacter.differentiable_completedLFunction hχi _
  have hdg : HasDerivAt g (-1) w := by
    exact (hasDerivAt_id w).const_sub (1:ℂ)
  have hm : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
  have hp₀ : p w≠0 := fun h => hm ((Complex.cpow_eq_zero_iff ..).mp h).1
  have hp' : DifferentiableAt ℂ p w := by
    unfold p
    exact (differentiableAt_id.sub_const _).const_cpow (Or.inl hm)
  have hK : K≠0 := DirichletCharacter.rootNumber_ne_zero hp
  have hEq : (f ∘ g)=(fun z => (p z*K)*H z) := funext hp.completedLFunction_one_sub
  have hLog := congrArg (fun q : ℂ→ℂ => logDeriv q w) hEq
  rw [logDeriv_comp hf hdg.differentiableAt,hdg.deriv,
    logDeriv_fun_mul (f:=fun z => p z*K) (g:=H) w (mul_ne_zero hp₀ hK) hV (hp'.mul_const K) hH,
    logDeriv_mul_const w K hK] at hLog
  have hP := harper_conductor_logDeriv (m:=m) w
  change logDeriv p w=Complex.log (m:ℂ) at hP
  rw [hP] at hLog
  simpa only [mul_neg,mul_one] using hLog

private theorem harper_GammaR_diff {w : ℂ} (h : Gammaℝ w≠0) :
    DifferentiableAt ℂ Gammaℝ w := by
  have hG : ∀ n : ℕ, w/2 ≠ -(n:ℂ) := by
    intro n hn
    apply h
    rw [Gammaℝ_def,hn,Gamma_neg_nat_eq_zero,mul_zero]
  change DifferentiableAt ℂ (fun s : ℂ => (Real.pi:ℂ)^(-s/2)*Gamma (s/2)) w
  apply DifferentiableAt.mul
  · apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · exact (Complex.differentiableAt_Gamma (w/2) hG).comp w (by fun_prop)

private theorem harper_gammaFactor_diff {m : ℕ} (χ : DirichletCharacter ℂ m)
    {w : ℂ} (h : χ.gammaFactor w≠0) : DifferentiableAt ℂ χ.gammaFactor w := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def] at h
    exact (harper_GammaR_diff h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => he.gammaFactor_def z)
  · rw [ho.gammaFactor_def] at h
    have H := (harper_GammaR_diff h).comp w (by fun_prop :
      DifferentiableAt ℂ (fun z : ℂ => z+1) w)
    exact H.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ho.gammaFactor_def z)

private theorem harper_logDeriv_ordinary {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) {w : ℂ} (h : χ.LFunction w≠0) :
    logDeriv χ.LFunction w = logDeriv χ.completedLFunction w-logDeriv χ.gammaFactor w := by
  have hm : m≠1 := fun hn => hχ (DirichletCharacter.level_one' χ hn)
  have hEq : χ.LFunction=(fun z => χ.completedLFunction z/χ.gammaFactor z) :=
    funext fun z => χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hm)
  have hC : χ.completedLFunction w≠0 := by
    intro hc
    exact h (by
      rw [hEq]
      change χ.completedLFunction w/χ.gammaFactor w=0
      rw [hc,zero_div])
  have hGa : χ.gammaFactor w≠0 := by
    intro hg
    exact h (by
      rw [hEq]
      change χ.completedLFunction w/χ.gammaFactor w=0
      rw [hg,div_zero])
  rw [hEq,logDeriv_fun_div w hC hGa (χ.differentiable_completedLFunction hχ _)
    (harper_gammaFactor_diff χ hGa)]

/-- Actual ordinary log-derivative reflection at nonzero oscillatory
frequency. The two literal Gamma log derivatives, together with the
conductor term, are the source's archimedean correction. -/
theorem smoothHarper_ordinary_logDeriv_imaginary {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1) {τ : ℝ} (hτ : τ≠0) :
    let z := (τ:ℂ)*I;
    -logDeriv χ.LFunction z =
      Complex.log (m:ℂ)+logDeriv (χ⁻¹).LFunction (1-z)+
        logDeriv χ.gammaFactor z+logDeriv (χ⁻¹).gammaFactor (1-z) := by
  dsimp only
  let z := (τ:ℂ)*I
  have hRe : (1-z).re=1 := by simp [z,Complex.sub_re,Complex.mul_re]
  have hχi : χ⁻¹≠1 := by simpa using hχ
  have hRight := (χ⁻¹).LFunction_ne_zero_of_one_le_re (Or.inl hχi) hRe.ge
  have hCompleted := (χ⁻¹).completedLFunction_ne_zero_of_one_le_re (Or.inl hχi) hRe.ge
  have hLeft := smoothHarper_LFunction_imaginary_ne_zero χ hp hτ
  have h := smoothHarper_completed_logDeriv_reflection χ hp hχ (1-z) hCompleted
  rw [show 1-(1-z)=z by ring] at h
  rw [harper_logDeriv_ordinary χ hχ hLeft,harper_logDeriv_ordinary _ hχi hRight]
  linear_combination h

end
end Patience.Sharp
