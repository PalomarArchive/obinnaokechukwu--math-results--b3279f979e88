module
public import Patience.ButsonMajorHarperFullBand

/-! # Finite unit-band covering for the contour height choice

Every actual zero in a covered set belongs to an actual unit band.
This lets the true Jensen multiplicity estimate charge exactly the
number of bands in the cover. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set
noncomputable section

theorem smoothHarperShifted_count_of_unit_band_cover :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ≠1 → ∀ (τ B : ℝ), 0≤B → ∀ (C : Finset ℝ) (S : Finset ℂ),
      (∀ v∈C, |v|≤B) →
      (∀ w∈S, 0<w.re ∧ w.re<1 ∧ χ.LFunction (w+(τ:ℂ)*I)=0 ∧
        ∃ v∈C, |w.im-v|≤1) →
      (S.card:ℝ)≤(C.card:ℝ)*
        (2*(Real.log (16*((m:ℝ)+1)*(|τ|+B+4)/c)/Real.log ((31/16)/(15/8)))) := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarper_LFunction_full_band_multiplicity
  refine ⟨c,hc,?_⟩
  intro m _ χ hp hχ τ B hB₀ C S hC hS
  let G (v : ℝ) := S.filter (fun w => |w.im-v|≤1)
  let V (w : ℂ) := w+(τ:ℂ)*I
  have hVI : Function.Injective V := fun _ _ h => add_right_cancel h
  let A := 2*(Real.log (16*((m:ℝ)+1)*(|τ|+B+4)/c)/Real.log ((31/16)/(15/8)))
  have hCover : S⊆C.biUnion G := by
    intro w hw
    obtain ⟨_,_,_,v,hv,hd⟩ := hS w hw
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hw,hd⟩⟩
  have hG (v : ℝ) (hv : v∈C) : ((G v).card:ℝ)≤A := by
    let U := (G v).image V
    obtain hU := hJ m χ hp hχ (v+τ) U (fun ρ hρ => by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨h₁,h₂,_,_⟩ := hS w ((Finset.mem_filter.mp hw).1)
      have hr : (V w).re=w.re := by simp [V,Complex.mul_re]
      have hi : (V w).im=w.im+τ := by simp [V,Complex.mul_im]
      rw [hr,hi,show w.im+τ-(v+τ)=w.im-v by ring]
      exact ⟨h₁,h₂,(Finset.mem_filter.mp hw).2⟩)
    have hm (ρ : ℂ) (hρ : ρ∈U) : 1≤analyticOrderNatAt χ.LFunction ρ := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨_,_,hz,_⟩ := hS w ((Finset.mem_filter.mp hw).1)
      obtain ⟨k,hk,hOrd⟩ := smoothHarperShiftedLFunction_order χ τ hχ hz
      rw [smoothHarperShiftedLFunction_order_eq χ hχ τ w] at hOrd
      unfold analyticOrderNatAt V
      rw [hOrd]
      simpa using (show 1≤k by omega)
    have hCard : U.card≤∑ ρ ∈ U, analyticOrderNatAt χ.LFunction ρ := by
      simpa only [Finset.sum_const,smul_eq_mul,mul_one] using Finset.sum_le_sum hm
    have hGC : U.card=(G v).card := Finset.card_image_of_injective _ hVI
    have hCv := hC v hv
    have hvB : |v+τ|≤|τ|+B := (abs_add_le v τ).trans (by linarith)
    have hlogD : 0≤Real.log ((31/16)/(15/8)) := Real.log_nonneg (by norm_num)
    rw [hGC] at hCard
    exact (show ((G v).card:ℝ)≤((∑ ρ ∈ U,analyticOrderNatAt χ.LFunction ρ : ℕ):ℝ)
      by exact_mod_cast hCard).trans (hU.trans (by
        unfold A
        gcongr
        ))
  have HH : S.card≤∑ v ∈ C,(G v).card :=
    (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ v ∈ C,(G v).card : ℕ):ℝ) := by exact_mod_cast HH
    _ = ∑ v ∈ C,((G v).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _v ∈ C,A := Finset.sum_le_sum hG
    _ = _ := by simp [A,nsmul_eq_mul]

end
end Patience.Sharp
