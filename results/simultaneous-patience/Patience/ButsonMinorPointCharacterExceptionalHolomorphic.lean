module
public import Patience.ButsonMinorPointCharacterExceptionalPole
public import Mathlib.Analysis.Calculus.DSlope

/-! # Exact holomorphic subtraction of the exceptional simple pole

This gives the literal regular part of the signed Perron integrand.
Its analyticity is proved, not taken as a residue hypothesis.
The global zero-free rectangle and quantitative remainder are separate.
-/

@[expose] public section
namespace Patience.Sharp
open Real Complex
noncomputable section

/-- The exact numerator of the signed incoming pole. -/
def smoothCharacterPerronPoleNumerator (x : ℝ) (s : ℂ) : ℂ :=
  -Complex.exp (s*(Real.log x:ℂ))/s

/-- The regular integrand after removing the exceptional simple pole. -/
def smoothCharacterPerronRegular {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (x : ℝ) (β s : ℂ) : ℂ :=
  dslope (smoothCharacterPerronPoleNumerator x) β s +
    smoothCharacterPerronPoleNumerator x s *
      (deriv (dslope χ.LFunction β) s / dslope χ.LFunction β s)

private theorem characterPerronPoleNumerator_analytic {x : ℝ} {s : ℂ} (hs : s≠0) :
    AnalyticAt ℂ (smoothCharacterPerronPoleNumerator x) s := by
  unfold smoothCharacterPerronPoleNumerator
  exact (((analyticAt_id.mul analyticAt_const).cexp).neg).div analyticAt_id hs

private theorem character_dslope_LFunction_nonzero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {β s : ℂ} (hZ : χ.LFunction β=0)
    (hβ : deriv χ.LFunction β≠0) (hNo : s=β ∨ χ.LFunction s≠0) :
    dslope χ.LFunction β s≠0 := by
  rcases hNo with rfl | hNo
  · rwa [dslope_same]
  · intro he
    have hp := sub_smul_dslope_of_zero hZ s
    rw [he,smul_zero] at hp
    exact hNo hp.symm

/-- Actual holomorphic extension after removal of the signed simple
pole, pointwise wherever there is no other zero and the abscissa is
away from the denominator zero s=0. -/
theorem smoothCharacterPerronRegular_analytic {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {β s : ℂ}
    (hZ : χ.LFunction β=0) (hβ : deriv χ.LFunction β≠0)
    (hs : s≠0) (hNo : s=β ∨ χ.LFunction s≠0) :
    AnalyticAt ℂ (smoothCharacterPerronRegular χ x β) s := by
  have hG : ∀ z : ℂ, AnalyticAt ℂ (dslope χ.LFunction β) z := fun z =>
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).dslope β
  have hg : Differentiable ℂ (dslope χ.LFunction β) := fun z => (hG z).differentiableAt
  have hN := characterPerronPoleNumerator_analytic (x:=x) hs
  exact (hN.dslope β).add (hN.mul ((hg.deriv.analyticAt s).div (hG s)
    (character_dslope_LFunction_nonzero χ hZ hβ hNo)))

/-- Exact punctured identity: only the already-computed simple pole
is left outside the genuinely holomorphic expression. -/
theorem smoothCharacterPerronIntegrand_split {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {β s : ℂ}
    (hZ : χ.LFunction β=0) (hs : s≠β) (hNs : χ.LFunction s≠0) :
    Complex.exp (s*(Real.log x:ℂ))*smoothCharacterMangoldtLogDerivative χ s/s =
      smoothCharacterPerronPoleNumerator x β/(s-β)+smoothCharacterPerronRegular χ x β s := by
  let f := χ.LFunction
  let g := dslope f β
  let H := smoothCharacterPerronPoleNumerator x
  have hgf : ∀ s : ℂ, (s-β)*g s=f s := by
    intro z
    exact sub_smul_dslope_of_zero hZ z
  have hgs : DifferentiableAt ℂ g s :=
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).dslope β).differentiableAt
  have hd : deriv f s=g s+(s-β)*deriv g s := by
    have h₁ : DifferentiableAt ℂ (fun z : ℂ => z-β) s := differentiableAt_id.sub_const _
    rw [show f=(fun z => (z-β)*g z) from (funext hgf).symm,
      deriv_fun_mul h₁ hgs,deriv_sub_const,deriv_id'',one_mul]
  have hg₀ : g s≠0 := by
    intro h
    apply hNs
    change f s = 0
    rw [← hgf s,h,mul_zero]
  have hH : (s-β)*dslope H β s=H s-H β := sub_smul_dslope H β s
  change Complex.exp (s*(Real.log x:ℂ))*(-deriv f s/f s)/s =
    H β/(s-β)+(dslope H β s+H s*(deriv g s/g s))
  rw [hd,← hgf s]
  rw [show Complex.exp (s*(Real.log x:ℂ)) *
      (-(g s+(s-β)*deriv g s)/((s-β)*g s))/s =
      H s*((g s+(s-β)*deriv g s)/((s-β)*g s)) by
    unfold H smoothCharacterPerronPoleNumerator
    ring]
  have hHs : dslope H β s=(H s-H β)/(s-β) := by
    apply (eq_div_iff (sub_ne_zero.mpr hs)).mpr
    rw [mul_comm]
    exact hH
  rw [hHs]
  field_simp
  ring

end
end Patience.Sharp
