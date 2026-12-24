module
public import Patience.ButsonMajorPerronDamping

/-! # Exact Euler-product reduction to the source prime cosine mass

This implication is the first part of the proof of Hildebrand–Tenenbaum
Lemma 8(ii). The quantitative uniform lower bound for the mass is a
separate weighted prime theorem (their Lemma 6 and its corollary). -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Literal W of Hildebrand–Tenenbaum, preceding Eq. (3.18). -/
def smoothPerronPrimeCosineMass (y a τ : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, (1-cos (τ*log (p:ℝ)))*(p:ℝ)^(-a)

private theorem smoothPerron_factor_cosine {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0<a) (τ : ℝ) :
    ‖(1-smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I))⁻¹‖^2 ≤
      ((1-(p:ℝ)^(-a))⁻¹)^2 * exp (-(1-cos (τ*log (p:ℝ)))*(p:ℝ)^(-a)/2) := by
  let r := (p:ℝ)^(-a)
  let c := 1-cos (τ*log (p:ℝ))
  let d := (1-r)^2
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hr₀ : 0<r := rpow_pos_of_pos hp₀ _
  have hr : r<1 := rpow_lt_one_of_one_lt_of_neg hp₁ (neg_neg_of_pos ha)
  have hc₀ : 0≤c := sub_nonneg.mpr (cos_le_one _)
  have hc : c≤2 := by unfold c; linarith [neg_one_le_cos (τ*log (p:ℝ))]
  have hd : 0<d := by unfold d; positivity
  let t := 2*r*c/d
  have ht : 0≤t := by unfold t; positivity
  have hlog : t/(1+t) ≤ log (1+t) := by
    have h1 : 0<1+t := by linarith
    have h := log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [log_inv] at h
    have h' : 1-(1+t)⁻¹ ≤ log (1+t) := by linarith
    have he : 1-(1+t)⁻¹=t/(1+t) := by field_simp; ring
    rwa [he] at h'
  have hden : d+2*r*c ≤ 4 := by
    have h₁ : 2*r*c ≤ (2*r)*2 := mul_le_mul_of_nonneg_left hc (by positivity)
    have h₂ : r^2≤r := by nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr.le)]
    unfold d
    nlinarith
  have hden₀ : 0<d+2*r*c := by positivity
  have hrat : r*c/2 ≤ t/(1+t) := by
    have he : t/(1+t) = (2*r*c)/(d+2*r*c) := by
      unfold t
      field_simp
    rw [he]
    apply (le_div_iff₀ hden₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hden (by positivity : 0≤r*c/2)]
  have hnorm := smoothPerron_factor_norm_sq p a τ hp
  rw [norm_inv,inv_pow,hnorm]
  change (d+2*r*c)⁻¹ ≤ ((1-r)⁻¹)^2 * exp (-c*r/2)
  have he : d+2*r*c = d*(1+t) := by unfold t; field_simp
  rw [he,mul_inv_rev,inv_pow]
  change (1+t)⁻¹*d⁻¹ ≤ d⁻¹*exp (-c*r/2)
  rw [mul_comm _ d⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  rw [← exp_log (show 0<1+t by positivity),← exp_neg,exp_le_exp]
  have h := hrat.trans hlog
  linarith [show c*r=r*c by ring]

/-- For arbitrary imaginary coordinate, the true Euler product is
attenuated by exp(−W/4), with no assumption about the prime mass W.
This is the source reduction; the numeric 1/4 is sufficient in (3.16). -/
theorem smoothPerronEuler_cosine_damping {a : ℝ} (ha : 0<a) (y τ : ℝ) :
    ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤
      friableRealZeta y a*exp (-(smoothPerronPrimeCosineMass y a τ)/4) := by
  let pset := saddlePrimes y
  let F (p : ℕ) := (1-smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I))⁻¹
  let A (p : ℕ) := (1-(p:ℝ)^(-a))⁻¹
  let W (p : ℕ) := (1-cos (τ*log (p:ℝ)))*(p:ℝ)^(-a)
  have hsq : ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖^2 ≤
      (friableRealZeta y a*exp (-(smoothPerronPrimeCosineMass y a τ)/4))^2 := by
    calc
      _ = ∏ p ∈ pset, ‖F p‖^2 := by
        change ‖∏ p ∈ pset, F p‖^2 = _
        rw [norm_prod,Finset.prod_pow]
      _ ≤ ∏ p ∈ pset, (A p)^2*exp (-(W p)/2) := by
        apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        intro p hp
        simpa only [F,A,W,neg_mul] using smoothPerron_factor_cosine (mem_saddlePrimes.mp hp).1 ha τ
      _ = _ := by
        unfold A W friableRealZeta smoothPerronPrimeCosineMass
        rw [Finset.prod_mul_distrib,Finset.prod_pow,← Real.exp_sum,mul_pow,← Real.exp_natCast_mul]
        congr 2
        change (∑ p ∈ saddlePrimes y, -(W p)/2) = 2*(-(∑ p ∈ saddlePrimes y,W p)/4)
        simp only [div_eq_mul_inv,Finset.sum_neg_distrib,← Finset.sum_mul]
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by
    exact mul_nonneg (friableRealZeta_pos y ha).le (exp_pos _).le)).mp hsq

end
end Patience.Sharp
