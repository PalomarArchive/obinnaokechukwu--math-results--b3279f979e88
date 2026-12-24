module
public import Patience.ButsonMajorHarperShiftedPerron
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.LogDeriv

/-! # Local residue at an actual zero in Harper Appendix A.1

At a zero of multiplicity k, the logarithmic derivative has principal
part k/(s−ρ). In the actual shifted ordinary Perron integrand this
gives −k·X^(ρ−iτ)/(ρ−iτ), provided the pole is not the separate
kernel pole s=0. The remainder is analytic across the zero.
This is a local identity, not a global contour or zero estimate. -/

@[expose] public section
namespace Patience.Sharp
open Filter Set Real
open scoped Topology
noncomputable section

private theorem harper_logDeriv_local {f : ℂ → ℂ} {w : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f w) (hk : analyticOrderAt f w=k) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, logDeriv f z=(k:ℂ)/(z-w)+g z := by
  obtain ⟨p,hp,hp₀,hEq⟩ := hf.analyticOrderAt_eq_natCast.mp hk
  let q (z : ℂ) := (z-w)^k
  have hEq' : f =ᶠ[𝓝[≠] w] fun z => q z*p z := by
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds] with z hz
    simpa only [q,smul_eq_mul] using hz
  have hP' : ∀ᶠ z in 𝓝 w, p z≠0 := hp.continuousAt (isOpen_ne.mem_nhds hp₀)
  have hAp : AnalyticAt ℂ (logDeriv p) w := by
    exact hp.deriv.div hp hp₀
  refine ⟨logDeriv p,hAp,?_⟩
  have hNe : ∀ᶠ z in 𝓝[≠] w, z≠w := self_mem_nhdsWithin
  filter_upwards [logDeriv_congr_nhdsNE hEq',hNe,hP'.filter_mono nhdsWithin_le_nhds,
    hp.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz hw hpz hpA
  have hqz : q z≠0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have hq : DifferentiableAt ℂ q z := by unfold q; fun_prop
  rw [hz,logDeriv_fun_mul z hqz hpz hq hpA.differentiableAt]
  unfold q
  rw [logDeriv_fun_pow (f:=fun s : ℂ => s-w) (by fun_prop)]
  simp only [logDeriv_apply,deriv_sub_const,deriv_id'',div_eq_mul_inv,one_mul]

private theorem harper_logDeriv_weighted_residue {f P : ℂ → ℂ} {w : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f w) (hP : AnalyticAt ℂ P w) (hk : analyticOrderAt f w=k) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R w ∧
      ∀ᶠ z in 𝓝[≠] w, -(P z*logDeriv f z) =
        (-(k:ℂ)*P w)/(z-w)+R z := by
  obtain ⟨g,hg,hEq⟩ := harper_logDeriv_local hf hk
  let R (z : ℂ) := -(k:ℂ)*dslope P w z-P z*g z
  have hR : AnalyticAt ℂ R w := (analyticAt_const.mul (hP.dslope _)).sub (hP.mul hg)
  refine ⟨R,hR,?_⟩
  have hNe : ∀ᶠ z in 𝓝[≠] w, z≠w := self_mem_nhdsWithin
  filter_upwards [hEq,hNe] with z hz hzw
  rw [hz]
  unfold R
  rw [dslope_of_ne P hzw,slope_def_field]
  ring

private theorem harper_shifted_deriv {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (τ : ℝ) (hχ : χ≠1) (z : ℂ) :
    deriv (fun z : ℂ => χ.LFunction (z+(τ:ℂ)*Complex.I)) z =
      deriv χ.LFunction (z+(τ:ℂ)*Complex.I) := by
  have hd := (χ.differentiable_LFunction hχ).differentiableAt (x:=z+(τ:ℂ)*Complex.I)
  have hi := (hasDerivAt_id z).add_const ((τ:ℂ)*Complex.I)
  simpa only [Function.comp_def,id_eq,mul_one] using (hd.hasDerivAt.comp z hi).deriv

/-- The actual nonprincipal shifted Dirichlet L-function has finite
analytic order at every point, and its zeros have positive order. -/
theorem smoothHarperShiftedLFunction_order {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (τ : ℝ) (hχ : χ≠1) {w : ℂ} (hzero : χ.LFunction (w+(τ:ℂ)*Complex.I)=0) :
    ∃ k : ℕ, 0<k ∧ analyticOrderAt (fun z : ℂ => χ.LFunction (z+(τ:ℂ)*Complex.I)) w=k := by
  let f (z : ℂ) := χ.LFunction (z+(τ:ℂ)*Complex.I)
  have hf : Differentiable ℂ f := by
    unfold f
    exact (χ.differentiable_LFunction hχ).comp (by fun_prop)
  have hU : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h₁ : f 1≠0 := by
    apply χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
    simp [Complex.add_re,Complex.mul_re]
  have hn : analyticOrderAt f w≠⊤ := hU.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ (1:ℂ)) (mem_univ w) (by
      rw [(hf.analyticAt 1).analyticOrderAt_eq_zero.mpr h₁]
      exact WithTop.zero_ne_top)
  let k := (analyticOrderAt f w).toNat
  have hk : analyticOrderAt f w=k := (ENat.natCast_toNat_eq_self.mpr hn).symm
  refine ⟨k,?_ ,hk⟩
  by_contra! h
  have hK : k=0 := by omega
  exact ((hf.analyticAt w).analyticOrderAt_eq_zero.mp (by simpa [hK] using hk)) hzero

/-- The literal local residue subtraction for the true shifted
ordinary Dirichlet L-function integrand. No zero hypothesis is hidden
in a chosen coefficient: k is the actual analytic order. -/
theorem smoothHarperShiftedMangoldt_zero_residue {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (x τ : ℝ) (hχ : χ≠1) {w : ℂ}
    (hw : w≠0) {k : ℕ}
    (hk : analyticOrderAt (fun z : ℂ => χ.LFunction (z+(τ:ℂ)*Complex.I)) w=k) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R w ∧
      ∀ᶠ z in 𝓝[≠] w,
        Complex.exp (z*(log x:ℂ))*
          smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
        (-(k:ℂ)*Complex.exp (w*(log x:ℂ))/w)/(z-w)+R z := by
  let f (z : ℂ) := χ.LFunction (z+(τ:ℂ)*Complex.I)
  let P (z : ℂ) := Complex.exp (z*(log x:ℂ))/z
  have hf : AnalyticAt ℂ f w := ((χ.differentiable_LFunction hχ).comp
    (by fun_prop : Differentiable ℂ (fun z : ℂ => z+(τ:ℂ)*Complex.I))).analyticAt w
  have hP : AnalyticAt ℂ P w := by unfold P; fun_prop
  obtain ⟨R,hR,hEq⟩ := harper_logDeriv_weighted_residue hf hP hk
  refine ⟨R,hR,?_⟩
  filter_upwards [hEq] with z hz
  have h₀ : logDeriv f z = -smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I) := by
    rw [logDeriv_apply,smoothCharacterMangoldtLogDerivative]
    unfold f
    rw [harper_shifted_deriv χ τ hχ]
    ring
  rw [h₀] at hz
  unfold P at hz
  have hleft :
      Complex.exp (z*(log x:ℂ))*smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z =
        -(Complex.exp (z*(log x:ℂ))/z *
          -smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)) := by ring
  rw [hleft,hz]
  ring

/-- Translation by the actual modulation does not change multiplicity. -/
theorem smoothHarperShiftedLFunction_order_eq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (τ : ℝ) (w : ℂ) :
    analyticOrderAt (fun z : ℂ => χ.LFunction (z+(τ:ℂ)*Complex.I)) w =
      analyticOrderAt χ.LFunction (w+(τ:ℂ)*Complex.I) := by
  let g (z : ℂ) := z+(τ:ℂ)*Complex.I
  have hg : AnalyticAt ℂ g w := by unfold g; fun_prop
  have hf : AnalyticAt ℂ χ.LFunction (g w) := (χ.differentiable_LFunction hχ).analyticAt _
  change analyticOrderAt (χ.LFunction ∘ g) w=analyticOrderAt χ.LFunction (g w)
  rw [hf.analyticOrderAt_comp hg]
  have he : (fun z => g z-g w)=(fun z : ℂ => z-w) := by
    funext z
    unfold g
    ring
  rw [he,analyticOrderAt_id_sub_const_self,mul_one]

/-- The genuine shifted nonprincipal Dirichlet L zero set in any
compact region is finite. This is topological finiteness, not a
quantitative zero count or density estimate. -/
theorem smoothHarperShiftedLFunction_zeros_finite {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (τ : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | χ.LFunction (z+(τ:ℂ)*Complex.I)=0}.Finite := by
  let f (z : ℂ) := χ.LFunction (z+(τ:ℂ)*Complex.I)
  have hf : Differentiable ℂ f := by
    unfold f
    exact (χ.differentiable_LFunction hχ).comp (by fun_prop)
  have hU : AnalyticOnNhd ℂ f K := fun z _ => hf.analyticAt z
  have hCd := hU.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hCd).subset ?_
  intro z hz
  rcases hz with ⟨hzK,hzZ⟩
  obtain ⟨k,hk,hzOrd⟩ := smoothHarperShiftedLFunction_order χ τ hχ hzZ
  refine ⟨hzK,?_⟩
  change ¬(analyticOrderAt f z=0 ∨ analyticOrderAt f z=⊤)
  rw [show analyticOrderAt f z=k from hzOrd]
  simp [hk.ne']

end
end Patience.Sharp
