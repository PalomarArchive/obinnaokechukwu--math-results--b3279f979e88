module
public import Patience.ButsonMajorHarperNormalGeneralRectangle
public import Patience.ButsonMajorHarperNormalAbel

/-! # Harper Lemma 1, exact second case from its post-zero-density prefix

The weighted envelope follows from the published unweighted prefix
estimate in Appendix A.1 on the actual positive range. The remaining
premise is a numerical estimate of the actual ordinary Λ sum; there is
no smooth-number premise here. -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

theorem smoothHarperSecondCase_of_prefix {m : ℕ} (χ : DirichletCharacter ℂ m)
    {y ε σ H B : ℝ} (hy : 2≤y) (hε : 0<ε) (hσ : 0≤σ) (hσ' : 99/100*ε<1-σ)
    (hH : 4≤H) (hm : 0<m) (hr : 0<χ.conductor) (hB : 0≤B) (t : ℝ)
    (hPrefix : ∀ u ∈ Icc (y^((1/100):ℝ)) y,
      ‖smoothCharacterMangoldtMoment u χ ((t:ℂ)*Complex.I)‖ ≤
        B*(u^(1-9/10*ε)+(log ((m:ℝ)*y*H))^2/H*u)) :
    ‖smoothCharacterMangoldtMoment y χ (smoothPerronLine σ t)‖ ≤
      (log 4+4+11*B)*smoothHarperLemmaOneEnvelope y ε σ H m χ.conductor := by
  let Q := (log ((m:ℝ)*y*H))^2/H
  have hH₀ : 0<H := by linarith
  have hy₀ : 0<y := by linarith
  have hQ : 0≤Q := div_nonneg (sq_nonneg _) hH₀.le
  have hσ₁ : σ<1 := by linarith
  have hb : (9/10:ℝ)*ε≤(10/11)*(1-σ) := by linarith
  have h := smoothCharacterMangoldtMoment_weighted_of_prefix χ t hy hσ hσ₁
    (show 0≤(9/10:ℝ)*ε by positivity) hb hB hQ hPrefix
  have hC : 0≤log 4+4+11*B := by positivity
  have hCB : B≤log 4+4+11*B := by
    have := log_nonneg (by norm_num : (1:ℝ)≤4)
    linarith
  have hr₁ : (1:ℝ)≤χ.conductor := by exact_mod_cast hr
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hlogR : 0≤log ((χ.conductor:ℝ)*H) := log_nonneg
    (one_le_mul_of_one_le_of_one_le hr₁ (by linarith))
  have hlogM : 0≤log (m:ℝ) := log_nonneg hm₁
  refine h.trans ?_
  unfold smoothHarperLemmaOneEnvelope
  have hTerm :
      B*Q*y^(1-σ)/(1-σ)≤(log 4+4+11*B)*
        (y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H)) := by
    have hU : 0≤y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H) := by positivity
    have he : B*Q*y^(1-σ)/(1-σ)=B*(y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H)) := by
      unfold Q
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hCB hU
  calc
    _ ≤ (log 4+4+11*B)*(y^(1-σ-9/10*ε)/(1-σ))+
        (log 4+4+11*B)*(y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H)) := by
      rw [mul_div_assoc]
      exact add_le_add le_rfl hTerm
    _ ≤ _ := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hC
      have h₁ : 0≤(log (m:ℝ))^((9/10):ℝ) := rpow_nonneg hlogM _
      have h₂ : 0≤1/ε := by positivity
      linarith only [hlogR,h₁,h₂]

end
end Patience.Sharp
