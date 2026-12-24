module
public import Patience.ButsonMajorHarperJensen
public import Patience.ButsonMajorHarperZeroReflection

/-! # Full critical-strip unit-band multiplicity count

Use the actual right-band Jensen bound on χ and on its inverse.
The exact functional equation reflects the left half without
changing multiplicities. This is the short-band input on zeros,
not the log-free zero-density theorem. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Complex
noncomputable section

theorem smoothHarper_LFunction_full_band_multiplicity :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ≠1 → ∀ (t : ℝ) (S : Finset ℂ),
      (∀ w∈S, 0<w.re ∧ w.re<1 ∧ |w.im-t|≤1) →
        ((∑ w ∈ S, analyticOrderNatAt χ.LFunction w : ℕ):ℝ) ≤
          2*(Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/Real.log ((31/16)/(15/8))) := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarper_LFunction_right_band_multiplicity
  refine ⟨c,hc,?_⟩
  intro m _ χ hp hχ t S hBand
  let P (w : ℂ) : Prop := (1/2:ℝ)≤w.re
  let R := S.filter P
  let L := S.filter (fun w => ¬P w)
  let F (w : ℂ) := 1-w
  have hFI : Function.Injective F := by
    intro u v h
    change 1-u=1-v at h
    linear_combination -h
  let A := Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/Real.log ((31/16)/(15/8))
  have hRight :=
    hJ m χ hχ t R (fun w hw => by
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hw
      exact ⟨hr,(hBand w hs).2.1.le,(hBand w hs).2.2⟩)
  have hχi : χ⁻¹≠1 := by simpa using hχ
  have hLeft :=
    hJ m (χ⁻¹) hχi (-t) (L.image F) (fun w hw => by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hS,hv'⟩ := Finset.mem_filter.mp hv
      obtain ⟨h₁,h₂,hT⟩ := hBand v hS
      have hRe : (F v).re=1-v.re := by simp [F]
      have hIm : (F v).im= -v.im := by simp [F]
      rw [hRe,hIm]
      have hmid : v.re<1/2 := lt_of_not_ge hv'
      refine ⟨by linarith,by linarith,?_⟩
      rw [show -v.im - -t= -(v.im-t) by ring,abs_neg]
      exact hT)
  have hOrders (w : ℂ) (hw : w∈L) :
      analyticOrderNatAt (χ⁻¹).LFunction (F w)=analyticOrderNatAt χ.LFunction w := by
    obtain ⟨h₁,h₂,_⟩ := hBand w ((Finset.mem_filter.mp hw).1)
    have hZ₀ : 0<(F w).re := by simp [F]; linarith
    have hZ₁ : (F w).re<1 := by simp [F]; linarith
    have h := smoothHarper_primitive_order_reflection χ hp hχ hZ₀ hZ₁
    rw [show 1-F w=w by unfold F; ring] at h
    unfold analyticOrderNatAt
    rw [h]
  have hLeft' : ((∑ w ∈ L,analyticOrderNatAt χ.LFunction w : ℕ):ℝ)≤A := by
    rw [Finset.sum_image hFI.injOn, abs_neg] at hLeft
    have hEq : (∑ w ∈ L,analyticOrderNatAt (χ⁻¹).LFunction (F w)) =
        ∑ w ∈ L,analyticOrderNatAt χ.LFunction w := Finset.sum_congr rfl hOrders
    rw [hEq] at hLeft
    exact hLeft
  have hSplit : (∑ w ∈ R,analyticOrderNatAt χ.LFunction w)+
      (∑ w ∈ L,analyticOrderNatAt χ.LFunction w) =
        ∑ w ∈ S,analyticOrderNatAt χ.LFunction w :=
    Finset.sum_filter_add_sum_filter_not S P _
  rw [← hSplit,Nat.cast_add]
  change _ ≤ 2*A
  linarith only [show ((∑ w ∈ R,analyticOrderNatAt χ.LFunction w : ℕ):ℝ)≤A from hRight,hLeft']

end
end Patience.Sharp
