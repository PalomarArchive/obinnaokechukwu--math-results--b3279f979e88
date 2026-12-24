module
public import Patience.ButsonMinorPointCharacterWedgePositive
public import Mathlib.Analysis.Calculus.LogDeriv

/-! # Actual principal finite Euler correction in Montgomery–Vaughan 11.1 -/

@[expose] public section
namespace Patience.Sharp
open Complex Real Filter Finset
open scoped Topology
noncomputable section

private def principalRemovedEuler (p : ℕ) (s : ℂ) : ℂ :=
  1-smoothPerronGeo p s

private theorem principalRemovedEuler_deriv (p : ℕ) (s : ℂ) :
    HasDerivAt (principalRemovedEuler p) (smoothPerronGeo p s*(Real.log (p:ℝ):ℂ)) s := by
  have h : HasDerivAt (fun z : ℂ => -z*(Real.log (p:ℝ):ℂ)) (-(Real.log (p:ℝ):ℂ)) s := by
    have hh := ((hasDerivAt_id s).neg.mul_const (Real.log (p:ℝ):ℂ))
    simp only [neg_mul,one_mul] at hh
    convert hh using 1
    funext z
    rfl
  have hh := h.cexp.const_sub 1
  change HasDerivAt (fun z => 1-cexp (-z*(Real.log (p:ℝ):ℂ))) _ s
  convert hh using 1
  unfold smoothPerronGeo
  ring

private theorem principalRemovedEuler_geo_le {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1<s.re) : ‖smoothPerronGeo p s‖≤1/2 := by
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  unfold smoothPerronGeo
  rw [Complex.norm_exp,show (-s*(Real.log (p:ℝ):ℂ)).re=Real.log (p:ℝ)*(-s.re) by
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring]
  rw [← rpow_def_of_pos hp0]
  calc
    _ ≤ (p:ℝ)^(-1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (p:ℝ)⁻¹ := rpow_neg_one _
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hp₂

private theorem principalRemovedEuler_norm_lower {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1<s.re) : (1:ℝ)/2≤‖principalRemovedEuler p s‖ := by
  have hg := principalRemovedEuler_geo_le hp hs
  have hh := norm_sub_le (principalRemovedEuler p s) (-smoothPerronGeo p s)
  rw [show principalRemovedEuler p s - -smoothPerronGeo p s=1 by unfold principalRemovedEuler; ring,
    norm_neg,norm_one] at hh
  linarith

private theorem principalRemovedEuler_logDeriv_bound {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1<s.re) : ‖logDeriv (principalRemovedEuler p) s‖≤Real.log (p:ℝ) := by
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hP : 0≤Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  change ‖deriv (principalRemovedEuler p) s / principalRemovedEuler p s‖≤_
  rw [(principalRemovedEuler_deriv p s).deriv,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hP]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (principalRemovedEuler_norm_lower hp hs))).mpr
  exact (mul_le_mul_of_nonneg_right ((principalRemovedEuler_geo_le hp hs).trans
    (principalRemovedEuler_norm_lower hp hs)) hP).trans_eq (mul_comm _ _)

private theorem sum_log_primeFactors_le {q : ℕ} [NeZero q] :
    (∑ p ∈ q.primeFactors, Real.log (p:ℝ))≤Real.log (q:ℝ) := by
  have hprod (p : ℕ) (hp : p∈q.primeFactors) : 0<(p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => (hprod p hp).ne')]
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hle : ∏ p ∈ q.primeFactors,p≤q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  rw [← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos)) (by exact_mod_cast hle)

/-- The actual principal logarithmic derivative differs from the actual
zeta logarithmic derivative by at most log(q) on Re(s)>1. -/
theorem smoothCharacterWedge_principal_Euler_error {q : ℕ} [NeZero q] {s : ℂ}
    (hs : 1<s.re) :
    ‖logDeriv (1:DirichletCharacter ℂ q).LFunction s-logDeriv riemannZeta s‖ ≤
      Real.log (q:ℝ) := by
  let F : ℂ → ℂ := ∏ p ∈ q.primeFactors, principalRemovedEuler p
  have hs₁ : s≠1 := by intro h; simp [h] at hs
  have heq : ((1:DirichletCharacter ℂ q).LFunction) =ᶠ[𝓝 s] fun z => F z*riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs₁] with z hz
    change DirichletCharacter.LFunctionTrivChar q z = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz]
    congr 1
    rw [show F z=∏ p ∈ q.primeFactors, principalRemovedEuler p z by simp [F,Finset.prod_apply]]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold principalRemovedEuler smoothPerronGeo
    rw [Complex.cpow_def_of_ne_zero (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg p)]
    congr 2
    ring
  have hF (p : ℕ) (hp : p∈q.primeFactors) : principalRemovedEuler p s≠0 :=
    norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le
      (principalRemovedEuler_norm_lower (Nat.prime_of_mem_primeFactors hp) hs))
  have hF0 : F s≠0 := by
    simpa only [F,Finset.prod_apply] using Finset.prod_ne_zero_iff.mpr hF
  have hD : DifferentiableAt ℂ F s :=
    DifferentiableAt.finsetProd fun p _ => (principalRemovedEuler_deriv p s).differentiableAt
  have hzD : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs₁
  have hLog : logDeriv (1:DirichletCharacter ℂ q).LFunction s =
      logDeriv (fun z => F z*riemannZeta z) s := by
    change deriv (1:DirichletCharacter ℂ q).LFunction s / (1:DirichletCharacter ℂ q).LFunction s =
      deriv (fun z => F z*riemannZeta z) s / (F s*riemannZeta s)
    rw [heq.deriv_eq,heq.eq_of_nhds]
  rw [hLog]
  change ‖logDeriv (F*riemannZeta) s-logDeriv riemannZeta s‖≤_
  rw [logDeriv_mul _ hF0 (riemannZeta_ne_zero_of_one_lt_re hs) hD hzD,
    add_sub_cancel_right]
  unfold F
  rw [logDeriv_prod hF (fun p _ => (principalRemovedEuler_deriv p s).differentiableAt)]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun p hp =>
    principalRemovedEuler_logDeriv_bound (Nat.prime_of_mem_primeFactors hp) hs).trans
    sum_log_primeFactors_le)

end
end Patience.Sharp
