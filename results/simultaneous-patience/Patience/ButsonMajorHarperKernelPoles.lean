module
public import Patience.ButsonMajorHarperZeroResidue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The separate kernel pole and shifted trivial zero in Harper A.1

For a primitive nonprincipal character and nonzero real frequency τ,
the point iτ is not a zero. The Perron pole at s=0 has the actual
−L'(iτ)/L(iτ) residue. An even character's actual L-function has
a simple zero at 0; this contributes a distinct pole at s=−iτ.
No Γ-factor cancellation or horizontal asymptotic is claimed here. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set Complex
open scoped Topology
noncomputable section

/-- A primitive Dirichlet L-function is nonvanishing on the
imaginary axis away from its possible trivial zero at 0. -/
theorem smoothHarper_LFunction_imaginary_ne_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsPrimitive) {τ : ℝ} (hτ : τ≠0) :
    χ.LFunction ((τ:ℂ)*Complex.I)≠0 := by
  have hre : ((τ:ℂ)*Complex.I).re=0 := by simp [Complex.mul_re]
  have him : ((τ:ℂ)*Complex.I).im=τ := by simp [Complex.mul_im]
  intro h
  have hg := ((χ.LFunction_eq_zero_iff_of_re_nonpos hχ) (hre.le)).mp h |>.1
  by_cases he : χ.Even
  · obtain ⟨n,hn⟩ := (χ.gammaFactor_eq_zero_iff_of_even he).mp hg
    have H := congrArg Complex.im hn
    rw [him] at H
    simp at H
    exact hτ H
  · have ho : χ.Odd := χ.even_or_odd.resolve_left he
    obtain ⟨n,hn⟩ := (χ.gammaFactor_eq_zero_iff_of_odd ho).mp hg
    have H := congrArg Complex.im hn
    rw [Complex.add_im,him] at H
    simp at H
    exact hτ H

/-- For τ≠0 and primitive nonprincipal χ the actual term at the
Perron kernel pole is the ordinary log derivative at iτ. -/
theorem smoothHarperShiftedMangoldt_kernel_residue {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1)
    (x : ℝ) {τ : ℝ} (hτ : τ≠0) :
    ∃ R : ℂ→ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      Complex.exp (z*(Real.log x:ℂ))*
        smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
        smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I)/z+R z := by
  let W (z : ℂ) := z+(τ:ℂ)*Complex.I
  let P (z : ℂ) := Complex.exp (z*(Real.log x:ℂ))*
    smoothCharacterMangoldtLogDerivative χ (W z)
  have hV : AnalyticAt ℂ χ.LFunction (W 0) := (χ.differentiable_LFunction hχ).analyticAt _
  have hn : χ.LFunction (W 0)≠0 := by
    simpa [W] using smoothHarper_LFunction_imaginary_ne_zero χ hp hτ
  have hA : AnalyticAt ℂ P 0 := by
    unfold P
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ =>
      Complex.exp (z*(Real.log x:ℂ))) 0).mul
      ((hV.deriv.neg.div hV hn).comp (by unfold W; fun_prop))
  refine ⟨dslope P 0,hA.dslope _,?_⟩
  have hNe : ∀ᶠ z in 𝓝[≠] (0:ℂ), z≠0 := self_mem_nhdsWithin
  filter_upwards [hNe] with z hz
  change P z/z=_
  rw [dslope_of_ne P hz,slope_def_field,sub_zero,← add_div]
  have h₀ : P 0=smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I) := by
    simp [P,W]
  rw [← h₀]
  ring

/-- The actual even primitive nonprincipal Dirichlet L has a simple zero
at the origin. This uses the real Gamma residue and the completed
functional equation, not a generic zero-multiplicity assumption. -/
theorem smoothHarper_LFunction_even_order_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1) (he : χ.Even) :
    analyticOrderAt χ.LFunction (0:ℂ)=1 := by
  have hm : m≠1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  have hχi : χ⁻¹≠1 := by simpa using hχ
  have hC₀ : χ.completedLFunction 0≠0 := by
    have H := hp.completedLFunction_one_sub (1:ℂ)
    rw [sub_self] at H
    rw [H]
    have h := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹
      (Or.inl hχi : χ⁻¹≠1 ∨ (1:ℂ)≠1) (show (1:ℝ)≤(1:ℂ).re by simp)
    have hM : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
    have hpow : (m:ℂ)^((1:ℂ)-1/2)≠0 := fun H => hM ((Complex.cpow_eq_zero_iff ..).mp H).1
    exact mul_ne_zero (mul_ne_zero hpow (DirichletCharacter.rootNumber_ne_zero hp)) h
  have hL₀ : χ.LFunction 0=0 := by
    apply (χ.LFunction_eq_zero_iff_of_re_nonpos hp (by simp : (0:ℂ).re≤0)).mpr
    exact ⟨(χ.gammaFactor_eq_zero_iff_of_even he).mpr ⟨0,by norm_num⟩,Or.inl hm⟩
  have hC : ContinuousAt χ.completedLFunction 0 :=
    (χ.differentiable_completedLFunction hχ 0).continuousAt
  have hlim : Tendsto (fun z : ℂ => χ.LFunction z/z) (𝓝[≠] (0:ℂ))
      (𝓝 (χ.completedLFunction 0/2)) := by
    have h := (hC.mono_left nhdsWithin_le_nhds).div Gammaℝ_residue_zero
      (show (2:ℂ)≠0 by norm_num)
    apply h.congr
    intro z
    change χ.completedLFunction z/(z*Gammaℝ z)=χ.LFunction z/z
    rw [χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hm),he.gammaFactor_def]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hd : HasDerivAt χ.LFunction (χ.completedLFunction 0/2) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    simpa only [slope_fun_def_field,hL₀,sub_zero] using hlim
  exact ((χ.differentiable_LFunction hχ).analyticAt
    0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL₀
      (by rw [hd.deriv]; exact div_ne_zero hC₀ (by norm_num))

/-- In the source strip −1<Re(s)≤0 the only possible shifted trivial
zero is the even-character zero at −iτ. The ordinary kernel pole
is at s=0 and is different when τ≠0. -/
theorem smoothHarperShiftedLFunction_left_strip_zeros {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1)
    (τ : ℝ) {w : ℂ} (hl : -1<w.re) (hr : w.re≤0) :
    χ.LFunction (w+(τ:ℂ)*Complex.I)=0 ↔ χ.Even ∧ w=-((τ:ℂ)*Complex.I) := by
  let z := w+(τ:ℂ)*Complex.I
  have hz : z.re=w.re := by simp [z,Complex.add_re,Complex.mul_re]
  have hm : m≠1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  rw [χ.LFunction_eq_zero_iff_of_re_nonpos hp (show z.re≤0 by rwa [hz])]
  rw [show (m≠1 ∨ z≠0) ↔ True from iff_true_intro (Or.inl hm),and_true]
  by_cases he : χ.Even
  · simp only [he,true_and]
    rw [χ.gammaFactor_eq_zero_iff_of_even he]
    constructor
    · rintro ⟨n,hn⟩
      have hrn := congrArg Complex.re hn
      change z.re=_ at hrn
      rw [hz] at hrn
      simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
        mul_zero,sub_zero] at hrn
      norm_num at hrn
      have hn₁ : (n:ℝ)<1 := by linarith
      have hn₀ : n=0 := Nat.lt_one_iff.mp (by exact_mod_cast hn₁)
      simp only [hn₀,Nat.cast_zero,mul_zero,neg_zero] at hn
      linear_combination hn
    · intro hw
      exact ⟨0,by unfold z; rw [hw]; simp⟩
  · have ho : χ.Odd := χ.even_or_odd.resolve_left he
    simp only [he,false_and,iff_false]
    rw [χ.gammaFactor_eq_zero_iff_of_odd ho]
    rintro ⟨n,hn⟩
    have hrn := congrArg Complex.re hn
    change (z+1).re=_ at hrn
    rw [Complex.add_re,hz,Complex.one_re] at hrn
    simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      mul_zero,sub_zero] at hrn
    norm_num at hrn
    linarith [show (0:ℝ)≤n by positivity]

/-- The even shifted trivial zero gives the exact source term
X^(−iτ)/(iτ), with no zero multiplicity left as a premise. -/
theorem smoothHarperShiftedMangoldt_trivial_residue {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1) (he : χ.Even)
    (x : ℝ) {τ : ℝ} (hτ : τ≠0) :
    ∃ R : ℂ→ℂ, AnalyticAt ℂ R (-((τ:ℂ)*Complex.I)) ∧
      ∀ᶠ z in 𝓝[≠] (-((τ:ℂ)*Complex.I)),
        Complex.exp (z*(Real.log x:ℂ))*
          smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
        (Complex.exp (-((τ:ℂ)*Complex.I)*(Real.log x:ℂ))/((τ:ℂ)*Complex.I))/
          (z+((τ:ℂ)*Complex.I))+R z := by
  let w := -((τ:ℂ)*Complex.I)
  have hw : w≠0 := by
    unfold w
    exact neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero)
  have hOrd : analyticOrderAt (fun z : ℂ => χ.LFunction (z+(τ:ℂ)*Complex.I)) w=(1:ℕ) := by
    rw [smoothHarperShiftedLFunction_order_eq χ hχ τ w,show w+(τ:ℂ)*Complex.I=0 by simp [w]]
    exact smoothHarper_LFunction_even_order_zero χ hp hχ he
  obtain ⟨R,hR,hEq⟩ := smoothHarperShiftedMangoldt_zero_residue χ x τ hχ hw hOrd
  refine ⟨R,hR,?_⟩
  filter_upwards [hEq] with z hz
  simpa only [w,sub_neg_eq_add,Nat.cast_one,neg_one_mul,neg_div_neg_eq] using hz

end
end Patience.Sharp
