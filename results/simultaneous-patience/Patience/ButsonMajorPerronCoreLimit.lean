module
public import Patience.ButsonMajorPerronCore

/-! # The signed central-saddle Gaussian limit

This follows the source's central Taylor and Gaussian domination
argument. The relative limit here is sufficient for two-sided
main-term comparison; it is not the sharper HT O(1/u) error. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

private theorem central_pointwise_limit {b : ℝ} (hb : 0<b)
    (x y : ℕ → ℝ)
    (hdata : ∀ᶠ n in atTop, 1<x n ∧ 2≤y n ∧ b≤smoothSaddle (x n) (y n) ∧
      0<smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n)))
    (hσ : Tendsto (fun n => (√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))⁻¹)
      atTop (𝓝 0))
    (hR : Tendsto (fun n => log (y n)/√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => smoothPerronCentralStandardized (x n) (y n) t) atTop
      (𝓝 (Complex.exp (-(t^2/2:ℝ):ℂ))) := by
  let a (n : ℕ) := smoothSaddle (x n) (y n)
  let V (n : ℕ) := smoothPerronRealVariance (y n) (a n)
  let s (n : ℕ) := √(V n)
  let r (n : ℕ) := log (y n)/s n
  let τ (n : ℕ) := t/s n
  let z (n : ℕ) := smoothPerronLine (a n) (τ n)
  let p (n : ℕ) := smoothPerronPhase (x n) (y n) (z n) -
    smoothPerronPhase (x n) (y n) (a n:ℂ)
  let q (n : ℕ) := (a n:ℂ)/z n
  let d := 1-(2:ℝ)^(-b)
  let C₁ := (2/d)*|t|^3/6
  let C₂ := (6/d^2)*|t|^4/6
  have hSome : Tendsto (fun n => C₁*r n+C₂*(r n)^2) atTop (𝓝 0) := by
    simpa using (hR.const_mul C₁).add ((hR.pow 2).const_mul C₂)
  have hP : Tendsto p atTop (𝓝 (-(t^2/2:ℝ):ℂ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a:=fun n => C₁*r n+C₂*(r n)^2)
    · filter_upwards [hdata] with n hn
      obtain ⟨hx,hy,ha,hv⟩ := hn
      have hs : 0<s n := sqrt_pos.mpr hv
      have H := smoothPerronPhase_saddle_quadratic hx hy hb ha (τ n)
      dsimp only at H
      change ‖smoothPerronPhase (x n) (y n) (z n) -
        (smoothPerronPhase (x n) (y n) (a n:ℂ) - ((τ n)^2*V n/2:ℝ))‖ ≤
        (2/d)*(log (y n))*V n*|τ n|^3/6 +
          ((6/d^2)*(log (y n))^2*V n)*|τ n|^4/6 at H
      have hV : V n=(s n)^2 := (sq_sqrt hv.le).symm
      have he : (τ n)^2*V n=t^2 := by unfold τ; rw [div_pow,hV,div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      rw [he] at H
      have hident : (p n - (-(t^2/2:ℝ):ℂ)) =
          smoothPerronPhase (x n) (y n) (z n) -
          (smoothPerronPhase (x n) (y n) (a n:ℂ)-(t^2/2:ℝ)) := by
        unfold p
        push_cast
        ring
      rw [hident]
      refine H.trans_eq ?_
      unfold C₁ C₂ r τ
      rw [hV,abs_div,abs_of_pos hs]
      field_simp
    · exact hSome
  have hQ : Tendsto q atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a:=fun n => (|t|/b)*(s n)⁻¹)
    · filter_upwards [hdata] with n hn
      obtain ⟨_,_,ha,hv⟩ := hn
      have hs : 0<s n := sqrt_pos.mpr hv
      have hzr : (z n).re=a n := by simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
      have hz : 0<‖z n‖ := (hb.trans_le ha).trans_le ((le_of_eq hzr.symm).trans (Complex.re_le_norm _))
      have hzn : z n≠0 := norm_pos_iff.mp hz
      have hza : b≤‖z n‖ := ha.trans ((le_of_eq hzr.symm).trans (Complex.re_le_norm _))
      unfold q
      rw [div_sub_one hzn,norm_div]
      have hnum : (a n:ℂ)-z n = -((τ n:ℝ):ℂ)*Complex.I := by unfold z smoothPerronLine; ring
      rw [hnum,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have hτ : |τ n|/b = (|t|/b)*(s n)⁻¹ := by unfold τ; rw [abs_div,abs_of_pos hs]; ring
      rw [← hτ]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hb hza
    · simpa only [mul_zero] using hσ.const_mul (|t|/b)
  have hmain : Tendsto (fun n => smoothPerronCentralNormalized (x n) (y n) t) atTop
      (𝓝 (Complex.exp (-(t^2/2:ℝ):ℂ))) := by
    change Tendsto (fun n => Complex.exp (p n)*q n) atTop _
    simpa only [mul_one,Function.comp_def] using ((Complex.continuous_exp.tendsto _).comp hP).mul hQ
  apply Tendsto.congr' _ hmain
  have he : 0<(1:ℝ)/(|t|+1) := by positivity
  filter_upwards [hdata,hR.eventually_lt_const he] with n hn hr
  obtain ⟨_,hy,_,hv⟩ := hn
  have hs : 0<s n := sqrt_pos.mpr hv
  have hl : 0<log (y n) := log_pos (by linarith)
  have hW : |t|≤s n/log (y n) := by
    apply (le_div_iff₀ hl).mpr
    have hh := (div_lt_iff₀ hs).mp hr
    rw [one_div,mul_comm _ (s n),← div_eq_mul_inv] at hh
    have hp := (lt_div_iff₀ (by positivity : 0 < |t| + 1)).mp hh
    linarith only [hp,hl]
  symm
  unfold smoothPerronCentralStandardized
  rw [indicator_of_mem (abs_le.mp hW)]

/-- As the variance grows and the logarithmic scale is small relative
to its square root, the true standardized central integral converges
to the full Gaussian mass. -/
theorem smoothPerronCentralStandardized_tendsto {b : ℝ} (hb : 0<b)
    (x y : ℕ → ℝ)
    (hdata : ∀ᶠ n in atTop, 1<x n ∧ 2≤y n ∧ b≤smoothSaddle (x n) (y n) ∧
      0<smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n)))
    (hσ : Tendsto (fun n => (√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))⁻¹)
      atTop (𝓝 0))
    (hR : Tendsto (fun n => log (y n)/√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, smoothPerronCentralStandardized (x n) (y n) t) atTop
      (𝓝 ((√(2*π):ℝ):ℂ)) := by
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  have hc : 0<c := by unfold c; positivity
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (smoothPerronCentralStandardized (x n) (y n)) volume := by
    filter_upwards [hdata] with n hn
    exact smoothPerronCentralStandardized_measurable (hb.trans_le hn.2.2.1)
  have hdom : ∀ᶠ n in atTop, ∀ᵐ t ∂volume,
      ‖smoothPerronCentralStandardized (x n) (y n) t‖ ≤ exp (-c*t^2) := by
    filter_upwards [hdata] with n hn
    exact Filter.Eventually.of_forall fun t =>
      smoothPerronCentralStandardized_bound hb hn.2.2.1 hn.2.1 hn.2.2.2 t
  have H := tendsto_integral_filter_of_dominated_convergence _ hmeas hdom
    (integrable_exp_neg_mul_sq hc)
    (Filter.Eventually.of_forall (central_pointwise_limit hb x y hdata hσ hR))
  have hRint : (∫ t : ℝ, exp (-(t^2/2))) = √(2*π) := by
    have he : (fun t : ℝ => exp (-(t^2/2))) = fun t : ℝ => exp (-(1/2:ℝ)*t^2) := by
      funext t; congr 1; ring
    rw [he,integral_gaussian]
    congr 1
    ring
  have hG : (∫ t : ℝ, Complex.exp (-(t^2/2:ℝ):ℂ)) = (√(2*π):ℝ) := by
    rw [← hRint]
    calc
      _ = (∫ t : ℝ, ((exp (-(t^2/2)):ℝ):ℂ)) := ?_
      _ = _ := integral_ofReal
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change Complex.exp (-(t^2/2:ℝ):ℂ) = ((exp (-(t^2/2)):ℝ):ℂ)
      rw [Complex.ofReal_exp,Complex.ofReal_neg]
  rwa [hG] at H

end
end Patience.Sharp
