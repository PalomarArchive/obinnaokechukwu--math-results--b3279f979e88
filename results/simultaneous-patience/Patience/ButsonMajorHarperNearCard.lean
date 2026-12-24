module
public import Patience.ButsonMajorHarperBandCover

/-! # Four bands suffice for the separated horizontal contour

The height varies only in (T,T+1). Thus the relevant zero set near
the two horizontal sides is covered by the four actual unit bands
centered at T,T+1,−T,−T−1 in shifted coordinates. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset
noncomputable section

theorem smoothHarperShifted_near_height_card :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ≠1 → ∀ τ T : ℝ, 1≤T → ∀ S : Finset ℂ,
      (∀ w∈S, 0<w.re ∧ w.re<1 ∧ χ.LFunction (w+(τ:ℂ)*I)=0 ∧
        T-1≤abs w.im ∧ abs w.im≤T+2) →
      (S.card:ℝ)≤4*
        (2*(Real.log (16*((m:ℝ)+1)*(|τ|+(T+1)+4)/c)/Real.log ((31/16)/(15/8)))) := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarperShifted_count_of_unit_band_cover
  refine ⟨c,hc,?_⟩
  intro m _ χ hp hχ τ T hT S hS
  let C : Finset ℝ := {T,T+1,-T,-(T+1)}
  let A := 2*(Real.log (16*((m:ℝ)+1)*(|τ|+(T+1)+4)/c)/Real.log ((31/16)/(15/8)))
  have hC : ∀ v∈C, |v|≤T+1 := by
    intro v hv
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with H | H | H | H
    · rw [H,abs_of_nonneg (by linarith)]
      linarith
    · rw [H,abs_of_nonneg (by linarith)]
    · rw [H,abs_neg,abs_of_nonneg (by linarith)]
      linarith
    · rw [H,abs_neg,abs_of_nonneg (by linarith)]
  have hCov (w : ℂ) (hw : w∈S) : ∃ v∈C, |w.im-v|≤1 := by
    obtain ⟨_,_,_,h₁,h₂⟩ := hS w hw
    by_cases h : 0≤w.im
    · rw [abs_of_nonneg h] at h₁ h₂
      by_cases h₃ : w.im≤T+1
      · exact ⟨T,by simp [C],abs_le.mpr ⟨by linarith,by linarith⟩⟩
      · exact ⟨T+1,by simp [C],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rw [abs_of_nonpos (by linarith)] at h₁ h₂
      by_cases h₃ : -(T+1)≤w.im
      · exact ⟨-T,by simp [C],abs_le.mpr ⟨by linarith,by linarith⟩⟩
      · exact ⟨-(T+1),by simp [C],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have h := hJ m χ hp hχ τ (T+1) (by linarith) C S hC
    (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(hS w hw).2.2.1,hCov w hw⟩)
  have hC₄ : C.card≤4 := by
    unfold C
    calc
      _ ≤ ({T+1,-T,-(T+1)}:Finset ℝ).card+1 := Finset.card_insert_le _ _
      _ ≤ (({-T,-(T+1)}:Finset ℝ).card+1)+1 := Nat.succ_le_succ (Finset.card_insert_le _ _)
      _ ≤ ((({-(T+1)}:Finset ℝ).card+1)+1)+1 := by
        exact Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))
      _ = 4 := by simp
  have hA : 0≤A := by
    have hm : (1:ℝ)≤m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    by_cases hArg : 1≤16*((m:ℝ)+1)*(|τ|+(T+1)+4)/c
    · unfold A
      exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hArg)
        (Real.log_nonneg (by norm_num)))
    · by_cases hcard : C.card=0
      · have : T∈C := by simp [C]
        have hh := Finset.card_pos.mpr ⟨T,this⟩
        omega
      · have hC₀ : 0<(C.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
        apply nonneg_of_mul_nonneg_right _ hC₀
        have hh : 0≤(C.card:ℝ)*A := (Nat.cast_nonneg S.card).trans h
        simpa only [mul_comm] using hh
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC₄) hA)

end
end Patience.Sharp
