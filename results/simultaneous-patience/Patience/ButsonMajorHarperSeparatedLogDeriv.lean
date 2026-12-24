module
public import Patience.ButsonMajorHarperFullBand
public import Patience.ButsonMinorMomentDirichletRemainder

/-! # Genuine local logarithmic-derivative estimate on separated sides

The actual Montgomery–Vaughan 11.1 zero sum is bounded using the
actual Jensen unit-band multiplicity bound. The distance-to-zeros
premise is observable and later supplied by the chosen contour. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Complex Set Metric MeromorphicOn
noncomputable section

theorem smoothHarper_logDeriv_le_of_separation :
    ∃ C D c : ℝ, 0<C ∧ 0<D ∧ 0<c ∧
      ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
      ∀ (σ t δ : ℝ), (5/6:ℝ)≤σ → σ≤2 → 0<δ →
        let s := (σ:ℂ)+(t:ℂ)*I
        (∀ ρ : ℂ, (2/3:ℝ)≤ρ.re → ρ.re<1 → |ρ.im-t|≤1 → χ.LFunction ρ=0 →
          δ≤‖s-ρ‖) →
        ‖logDeriv χ.LFunction s‖ ≤
          C*Real.log ((m:ℝ)*(|t|+4))+
          D*Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/δ := by
  obtain ⟨C,hC,hLocal⟩ := source_nonprincipal_logDeriv_remainder
  obtain ⟨c,hc,hBand⟩ := smoothHarper_LFunction_right_band_multiplicity
  let D := (Real.log ((31/16)/(15/8)))⁻¹
  have hD : 0<D := inv_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨C,D,c,hC,hD,hc,?_⟩
  intro m _ χ hχ σ t δ hσ hσ' hδ
  dsimp only
  intro hSep
  let s : ℂ := (σ:ℂ)+(t:ℂ)*I
  have hsR : s.re=σ := by simp [s,Complex.mul_re]
  have hsI : s.im=t := by simp [s,Complex.mul_im]
  have hNZ : χ.LFunction s≠0 := by
    intro hz
    have hRe : s.re<1 := by
      by_contra! H
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) H hz
    have h := hSep s (by rw [hsR]; linarith) hRe (by rw [hsI,sub_self,abs_zero]; norm_num) hz
    rw [sub_self,norm_zero] at h
    linarith
  obtain ⟨hS,hMult,hRemainder⟩ := hLocal m χ hχ σ t hσ hσ' hNZ
  let b : ℂ := (3/2:ℂ)+(t:ℂ)*I
  let f (w : ℂ) := χ.LFunction (w+b)
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
  let A := S.image (fun w => w+b)
  have hImage (w : ℂ) (hw : w∈S) :
      (2/3:ℝ)≤(w+b).re ∧ (w+b).re<1 ∧ |(w+b).im-t|≤1 ∧ χ.LFunction (w+b)=0 := by
    obtain ⟨hwN,hwZ⟩ := (hS w).mp hw
    have hbR : b.re=3/2 := by norm_num [b,Complex.div_re]
    have hbI : b.im=t := by norm_num [b,Complex.div_im]
    have hRe : (w+b).re<1 := by
      by_contra! H
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) H hwZ
    have hIm : |(w+b).im-t|≤1 := by
      rw [add_im,hbI,add_sub_cancel_right]
      exact ((Complex.abs_im_le_norm w).trans hwN).trans (by norm_num)
    refine ⟨?_,hRe,hIm,hwZ⟩
    rw [add_re,hbR]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hwN)).1]
  have hSumN :=
    hBand m χ hχ t A (fun ρ hρ => by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hρ
      have h := hImage w hw
      exact ⟨by linarith [h.1],h.2.1.le,h.2.2.1⟩)
  have hInj : (S:Set ℂ).InjOn (fun w => w+b) := fun _ _ _ _ h => add_right_cancel h
  rw [Finset.sum_image hInj] at hSumN
  let K (w : ℂ) := (d w:ℂ)*(s-(w+b))⁻¹
  have hK (w : ℂ) (hw : w∈S) :
      ‖K w‖≤(analyticOrderNatAt χ.LFunction (w+b):ℝ)*δ⁻¹ := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hImage w hw
    have hW := hSep (w+b) h₁ h₂ h₃ h₄
    change ‖(d w:ℂ)*(s-(w+b))⁻¹‖≤_
    have h := hMult w hw
    change d w=(analyticOrderNatAt χ.LFunction (w+b):ℤ) at h
    rw [h,norm_mul,norm_inv,Int.cast_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hW) (by positivity)
  have hSum : ‖∑ w ∈ S,K w‖≤
      Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/Real.log ((31/16)/(15/8))*δ⁻¹ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hK).trans ?_)
    rw [← Finset.sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right hSumN (inv_nonneg.mpr hδ.le)
  change ‖logDeriv χ.LFunction s-∑ w ∈ S,K w‖≤_ at hRemainder
  calc
    _ = ‖(logDeriv χ.LFunction s-∑ w ∈ S,K w)+∑ w ∈ S,K w‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖logDeriv χ.LFunction s-∑ w ∈ S,K w‖+‖∑ w ∈ S,K w‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hRemainder hSum).trans_eq (by unfold D; ring)

end
end Patience.Sharp
