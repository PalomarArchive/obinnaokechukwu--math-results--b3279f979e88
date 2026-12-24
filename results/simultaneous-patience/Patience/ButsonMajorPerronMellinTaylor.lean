module
public import Patience.ButsonMajorPerronMellinWeightedNorm
public import Mathlib.Analysis.Calculus.Taylor

/-! # Quantitative signed Taylor expansion of the actual Mellin multiplier -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

private theorem mellin_comp_line {f : ℂ→ℂ} {F z v : ℂ} {t : ℝ}
    (h : HasDerivAt f F (z+(t:ℂ)*v)) :
    HasDerivAt (fun s : ℝ => f (z+(s:ℂ)*v)) (F*v) t := by
  have hlin : HasDerivAt (fun u : ℝ => z+(u:ℂ)*v) v t := by
    have h₀ : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (hasDerivAt_const t z).add (h₀.mul_const v) using 1
    simp
  have H := (h.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt
  simpa [ContinuousLinearMap.smulRight_apply,Function.comp_def,mul_comm] using H.hasDerivAt

private theorem mellin_signed_ray {b ε K a ell t : ℝ} {v : ℂ}
    (hε : 0<ε) (hb : ε<b)
    (hK : ∀ (ell : ℝ) (z : ℂ), b≤z.re → z.re≤1 → |z.im|≤1 →
      ‖2*smoothMellinMoment ell 1 z+z*smoothMellinMoment ell 2 z‖≤
        K*(1+|ell|)^(ε-z.re))
    (ha : b≤a) (ha₁ : a≤1) (hv : v.re=0) (hv₁ : ‖v‖=1) (ht : 0≤t) (ht₁ : t≤1) :
    ‖smoothMellinWave ell ((a:ℂ)+(t:ℂ)*v) -
      (smoothMellinWave ell (a:ℂ)+((t:ℂ)*v)*
        (smoothMellinMoment ell 0 (a:ℂ)+(a:ℂ)*smoothMellinMoment ell 1 (a:ℂ)))‖ ≤
      K*(1+|ell|)^(ε-a)*t^2 := by
  let z (u : ℝ) := (a:ℂ)+(u:ℂ)*v
  let f (u : ℝ) := smoothMellinWave ell (z u)
  let f₁ (u : ℝ) := (smoothMellinMoment ell 0 (z u)+z u*smoothMellinMoment ell 1 (z u))*v
  let f₂ (u : ℝ) := (2*smoothMellinMoment ell 1 (z u)+z u*smoothMellinMoment ell 2 (z u))*v^2
  have hz (u : ℝ) : (z u).re=a := by simp [z,Complex.add_re,Complex.mul_re,hv]
  have hz₀ (u : ℝ) : 0<(z u).re := by rw [hz]; exact hε.trans (hb.trans_le ha)
  have hzI (u : ℝ) : (z u).im=u*v.im := by simp [z,Complex.add_im,Complex.mul_im]
  have hz0 : z 0=(a:ℂ) := by simp [z]
  have D₀ (u : ℝ) : HasDerivAt f (f₁ u) u :=
    mellin_comp_line (hasDerivAt_smoothMellinWave (hz₀ u) ell)
  have D₁ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    convert ((mellin_comp_line (hasDerivAt_smoothMellinWaveSlope (hz₀ u) ell)).mul_const v) using 1
    unfold f₂
    ring
  have E₁ : iteratedDeriv 1 f=f₁ := by
    rw [iteratedDeriv_succ (n:=0),iteratedDeriv_zero]
    exact funext fun u => (D₀ u).deriv
  have E₂ : iteratedDeriv 2 f=f₂ := by
    rw [iteratedDeriv_succ (n:=1),E₁]
    exact funext fun u => (D₁ u).deriv
  have hc₂ : Continuous f₂ := by
    have hcZ : Continuous z := by unfold z; fun_prop
    have hc (j : ℕ) : Continuous (fun u => smoothMellinMoment ell j (z u)) :=
      continuous_iff_continuousAt.mpr (fun u => (mellin_comp_line
        (hasDerivAt_smoothMellinMoment (hz₀ u) ell j)).continuousAt)
    exact (((hc 1).const_mul (2:ℂ)).add (hcZ.mul (hc 2))).mul_const _
  have hdiff : ContDiff ℝ (2:ℕ) f := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro n hn
      interval_cases n
      · simpa only [iteratedDeriv_zero] using continuous_iff_continuousAt.mpr
          (fun u => (D₀ u).continuousAt)
      · rw [E₁]; exact continuous_iff_continuousAt.mpr (fun u => (D₁ u).continuousAt)
      · rwa [E₂]
    · intro n hn
      interval_cases n
      · simpa only [iteratedDeriv_zero] using (show Differentiable ℝ f from fun u => (D₀ u).differentiableAt)
      · rw [E₁]; exact fun u => (D₁ u).differentiableAt
  let S := Icc (0:ℝ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
  have htS : t∈S := ⟨ht,ht₁⟩
  have h0S : (0:ℝ)∈S := ⟨le_rfl,zero_le_one⟩
  have hwithin (n : ℕ) (hn : n≤2) {u : ℝ} (hu : u∈S) :
      iteratedDerivWithin n f S u=iteratedDeriv n f u :=
    iteratedDerivWithin_eq_iteratedDeriv hS (hdiff.contDiffAt.of_le (by exact_mod_cast hn)) hu
  have H (u : ℝ) (hu : u∈S) :
      ‖iteratedDerivWithin 2 f S u‖≤K*(1+|ell|)^(ε-a) := by
    rw [hwithin 2 le_rfl hu,E₂]
    unfold f₂
    rw [norm_mul,norm_pow,hv₁,one_pow,mul_one]
    have hI : |(z u).im|≤1 := by
      rw [hzI,abs_mul,abs_of_nonneg hu.1]
      have Hv : |v.im|≤1 := (Complex.abs_im_le_norm v).trans_eq hv₁
      exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using Hv)
    simpa only [hz] using hK ell (z u) (by rwa [hz]) (by rwa [hz]) hI
  have hTaylor := taylor_mean_remainder_bound (n:=1) (a:=0) (b:=1) (x:=t)
    (f:=f) hdiff.contDiffOn htS H
  rw [taylorWithinEval_succ (n:=0),taylor_within_zero_eval,
    hwithin 1 (by decide) h0S,E₁] at hTaylor
  unfold f f₁ at hTaylor
  rw [hz0] at hTaylor
  norm_num [Nat.factorial,Complex.real_smul] at hTaylor
  convert hTaylor using 1
  · congr 1
    unfold z
    ring

/-- On the actual signed saddle line, the linear imaginary term is
retained and the second-order error carries the source slow-frequency
decay. This is the coefficient input for symmetric Gaussian cancellation. -/
theorem smoothMellinWave_signed_taylor {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ ell a τ : ℝ, b≤a → a≤1 → |τ|≤1 →
      ‖smoothMellinWave ell (smoothPerronLine a τ) -
        (smoothMellinWave ell (a:ℂ)+((τ:ℂ)*Complex.I)*
          (smoothMellinMoment ell 0 (a:ℂ)+(a:ℂ)*smoothMellinMoment ell 1 (a:ℂ)))‖ ≤
            C*(1+|ell|)^(ε-a)*τ^2 := by
  obtain ⟨C,hC,h⟩ := smoothMellinWave_oscillatory_two_derivatives hε hb
  refine ⟨C,hC,?_⟩
  intro ell a τ ha ha₁ hτ
  let v : ℂ := if 0≤τ then Complex.I else -Complex.I
  have hv : v.re=0 := by unfold v; split_ifs <;> simp
  have hv₁ : ‖v‖=1 := by unfold v; split_ifs <;> simp
  have he : ((|τ|:ℝ):ℂ)*v=(τ:ℂ)*Complex.I := by
    unfold v
    by_cases ht : 0≤τ
    · rw [ite_eq_left ht,abs_of_nonneg ht]
    · rw [ite_eq_right ht,abs_of_neg (lt_of_not_ge ht),Complex.ofReal_neg,neg_mul_neg]
  have h' := mellin_signed_ray (K:=C) (ell:=ell) hε hb
    (fun ell z hz hz₁ hzI => (h ell z hz hz₁ hzI).2.2) ha ha₁ hv hv₁ (abs_nonneg τ) hτ
  rwa [he,sq_abs] at h'

end
end Patience.Sharp
