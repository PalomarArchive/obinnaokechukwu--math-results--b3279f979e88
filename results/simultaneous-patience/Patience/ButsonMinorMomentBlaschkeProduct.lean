module
public import Patience.ButsonMinorMomentBlaschkeGeometry
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Tactic.Positivity

/-! Finite products of the reflected numerators in Montgomery–Vaughan
Lemma 6.3, with actual multiplicities and ordinary disk geometry. -/

@[expose] public section
namespace Patience.Sharp
open Complex Metric Set
open scoped Topology
noncomputable section

/-- The normalized numerator of a finite reciprocal Blaschke factor. -/
def sourceBlaschkeNumerator (R : ℝ) (w z : ℂ) : ℂ :=
  ((R:ℂ)^2-z*(star w))/(R:ℂ)

theorem sourceBlaschkeNumerator_ne_zero {R : ℝ} (hR : 0<R) {w z : ℂ}
    (hw : ‖w‖≤R) (hz : ‖z‖<R) :
    sourceBlaschkeNumerator R w z≠0 := by
  intro h
  have h0 : (R:ℂ)≠0 := ofReal_ne_zero.mpr hR.ne'
  have hEq : (R:ℂ)^2=z*(star w) := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp h).resolve_right h0
  have hNorm := congrArg norm hEq
  rw [norm_mul,norm_star,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le] at hNorm
  have hStrict : ‖z‖*‖w‖<R^2 :=
    (mul_le_mul_of_nonneg_left hw (norm_nonneg z)).trans_lt
      (by rw [pow_two]; exact mul_lt_mul_of_pos_right hz hR)
  linarith

theorem sourceBlaschkeNumerator_boundary {R : ℝ} (hR : 0<R) {w z : ℂ} (hz : ‖z‖=R) :
    ‖sourceBlaschkeNumerator R w z‖=‖z-w‖ := by
  rw [sourceBlaschkeNumerator,norm_div,source_blaschke_boundary_norm hR.le hz,
    Complex.norm_real,Real.norm_of_nonneg hR.le]
  exact mul_div_cancel_left₀ _ hR.ne'

theorem sourceBlaschkeNumerator_zero {R : ℝ} (hR : 0<R) (w : ℂ) :
    sourceBlaschkeNumerator R w 0=R := by
  unfold sourceBlaschkeNumerator
  rw [zero_mul,sub_zero,pow_two,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hR.ne')]

theorem sourceBlaschkeNumerator_logDeriv {R : ℝ} (hR : 0<R) {w z : ℂ} (hw : w≠0) :
    logDeriv (sourceBlaschkeNumerator R w) z=(z-(R:ℂ)^2/(star w))⁻¹ := by
  have hR' : (R:ℂ)≠0 := ofReal_ne_zero.mpr hR.ne'
  have hw' : star w≠0 := by simpa using hw
  have hE : sourceBlaschkeNumerator R w =
      fun z => (-(star w)/(R:ℂ))*(z-(R:ℂ)^2/(star w)) := by
    funext z
    unfold sourceBlaschkeNumerator
    field_simp; ring
  rw [hE,logDeriv_const_mul _ _ (div_ne_zero (neg_ne_zero.mpr hw') hR')]
  have hD : HasDerivAt (fun u : ℂ => u-(R:ℂ)^2/(star w)) 1 z :=
    (hasDerivAt_id z).sub_const _
  rw [logDeriv_apply,hD.deriv,one_div]

/-- The literal reflected-factor product with multiplicities. -/
def sourceBlaschkeProduct (R : ℝ) (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ w ∈ S, sourceBlaschkeNumerator R w z ^ m w

theorem sourceBlaschkeProduct_differentiable (R : ℝ) (S : Finset ℂ) (m : ℂ → ℕ) :
    Differentiable ℂ (sourceBlaschkeProduct R S m) := by
  unfold sourceBlaschkeProduct sourceBlaschkeNumerator
  fun_prop

theorem sourceBlaschkeProduct_ne_zero {R : ℝ} (hR : 0<R) {S : Finset ℂ} (m : ℂ → ℕ)
    (hw : ∀ w∈S, ‖w‖≤R) {z : ℂ} (hz : ‖z‖<R) :
    sourceBlaschkeProduct R S m z≠0 := by
  unfold sourceBlaschkeProduct
  exact Finset.prod_ne_zero_iff.mpr fun w hwS =>
    pow_ne_zero _ (sourceBlaschkeNumerator_ne_zero hR (hw w hwS) hz)

theorem sourceBlaschkeProduct_boundary {R : ℝ} (hR : 0<R) (S : Finset ℂ) (m : ℂ → ℕ)
    {z : ℂ} (hz : ‖z‖=R) :
    ‖sourceBlaschkeProduct R S m z‖=‖∏ w ∈ S, (z-w) ^ m w‖ := by
  simp only [sourceBlaschkeProduct,norm_prod,norm_pow,sourceBlaschkeNumerator_boundary hR hz]

theorem sourceBlaschkeProduct_center_norm {R : ℝ} (hR : 0<R) {S : Finset ℂ} (m : ℂ → ℕ)
    (hw : ∀ w∈S, ‖w‖≤R) :
    ‖∏ w ∈ S, ((0:ℂ)-w) ^ m w‖≤‖sourceBlaschkeProduct R S m 0‖ := by
  simp only [sourceBlaschkeProduct,norm_prod,norm_pow,sourceBlaschkeNumerator_zero hR,
    Complex.norm_real,Real.norm_of_nonneg hR.le,zero_sub,norm_neg]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    (fun w hwS => pow_le_pow_left₀ (norm_nonneg w) (hw w hwS) _)

theorem sourceBlaschkeProduct_logDeriv {R : ℝ} (hR : 0<R) {S : Finset ℂ} (m : ℂ → ℕ)
    (hw : ∀ w∈S, w≠0 ∧ ‖w‖≤R) {z : ℂ} (hz : ‖z‖<R) :
    logDeriv (sourceBlaschkeProduct R S m) z =
      ∑ w ∈ S, (m w:ℂ)*(z-(R:ℂ)^2/(star w))⁻¹ := by
  unfold sourceBlaschkeProduct
  rw [logDeriv_fun_prod (s:=S) (f:=fun w (u:ℂ) => sourceBlaschkeNumerator R w u ^ m w) (x:=z) (fun w hwS => pow_ne_zero _
    (sourceBlaschkeNumerator_ne_zero hR (hw w hwS).2 hz)) (by
      intro w hwS
      unfold sourceBlaschkeNumerator
      fun_prop)]
  apply Finset.sum_congr rfl
  intro w hwS
  rw [logDeriv_fun_pow (f:=sourceBlaschkeNumerator R w) (x:=z) (by unfold sourceBlaschkeNumerator; fun_prop),
    sourceBlaschkeNumerator_logDeriv hR (hw w hwS).1]

end
end Patience.Sharp
end
