module
public import Patience.ButsonMinorPointCharacterWedgePositive

/-! # Scalar inequalities in Montgomery–Vaughan Theorem 11.3

Cases 1–3, at the published choices δ=6(1−β) and δ=13(1−β).
These consume the local analytic error, not a zero-free assumption.
-/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- Case 1: the order-doubling character is nonprincipal, so the
third term contributes only to the already collected error. -/
theorem smoothCharacterWedge_case1_gap {d E : ℝ} (hd : 0<d)
    (h : 0≤3/(6*d)-4/(7*d)+E) : 1≤14*d*E := by
  have h₁ : 0≤d*(3/(6*d)-4/(7*d)+E) := mul_nonneg hd.le h
  have he : d*(3/(6*d)-4/(7*d)+E)=-1/14+d*E := by field_simp; ring
  rw [he] at h₁
  linarith

/-- Case 2: the principal pole at doubled ordinate leaves the exact
δ/(δ²+4γ²) correction. -/
theorem smoothCharacterWedge_case2_gap {d E γ : ℝ} (hd : 0<d) (hγ : 6*d≤|γ|)
    (h : 0≤3/(6*d)-4/(7*d)+(6*d)/((6*d)^2+4*γ^2)+E) : 1≤27*d*E := by
  have hden : (0:ℝ)<(6*d)^2+4*γ^2 := by positivity
  have hd2 : (6*d)^2≤γ^2 := by
    have hk := pow_le_pow_left₀ (show 0≤6*d by positivity) hγ 2
    simpa only [sq_abs] using hk
  have hc : (6*d)/((6*d)^2+4*γ^2)≤1/(30*d) := by
    apply (div_le_div_iff₀ hden (by positivity : 0<30*d)).mpr
    nlinarith
  have h' : 0≤3/(6*d)-4/(7*d)+1/(30*d)+E := by linarith
  have h₁ : 0≤d*(3/(6*d)-4/(7*d)+1/(30*d)+E) := mul_nonneg hd.le h'
  have he : d*(3/(6*d)-4/(7*d)+1/(30*d)+E)= -4/105+d*E := by field_simp; ring
  rw [he] at h₁
  linarith

/-- Case 3: nonzero smaller ordinate, with both conjugate zeros
contributing equally on the real line. -/
theorem smoothCharacterWedge_case3_gap {d E γ : ℝ} (hd : 0<d) (hγ : |γ|≤6*d)
    (h : 0≤1/(13*d)-(28*d)/((14*d)^2+γ^2)+E) : 1≤27*d*E := by
  have hden : (0:ℝ)<(14*d)^2+γ^2 := by positivity
  have hd2 : γ^2≤(6*d)^2 := by
    have hk := pow_le_pow_left₀ (abs_nonneg γ) hγ 2
    simpa only [sq_abs] using hk
  have hc : (28*d)/(232*d^2)≤(28*d)/((14*d)^2+γ^2) :=
    div_le_div_of_nonneg_left (by positivity) hden (by nlinarith)
  have h' : 0≤1/(13*d)-(28*d)/(232*d^2)+E := by linarith
  have h₁ : 0≤d*(1/(13*d)-(28*d)/(232*d^2)+E) := mul_nonneg hd.le h'
  have he : d*(1/(13*d)-(28*d)/(232*d^2)+E)= -33/754+d*E := by field_simp; ring
  rw [he] at h₁
  linarith

end
end Patience.Sharp
