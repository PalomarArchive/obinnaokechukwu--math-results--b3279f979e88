module
public import Patience.ButsonMajorHarperFiniteRemoval
public import Patience.ButsonMinorMomentRectanglePole

/-! # Exact finite zero sum on the shifted ordinary Perron rectangle

This establishes the actual finite contour identity from Appendix
A.1 before estimating the shifted sides. At nonzero frequency the
kernel pole is separate. The exact geometric elementary pole
integral connects local residues to the rectangle with positive orientation. -/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory Set Real
open scoped Interval Complex
noncomputable section

private def harperLine (s t : ℝ) : ℂ := (s:ℂ)+(t:ℂ)*Complex.I

private theorem harperLine_re (s t : ℝ) : (harperLine s t).re=s := by
  simp [harperLine,Complex.add_re,Complex.mul_re]

private theorem harperLine_im (s t : ℝ) : (harperLine s t).im=t := by
  simp [harperLine,Complex.add_im,Complex.mul_im]

private def harperRectIntegrable (F : ℂ→ℂ) (l r T : ℝ) : Prop :=
  IntervalIntegrable (fun s => F (harperLine s (-T))) volume l r ∧
  IntervalIntegrable (fun s => F (harperLine s T)) volume l r ∧
  IntervalIntegrable (fun t => F (harperLine r t)) volume (-T) T ∧
  IntervalIntegrable (fun t => F (harperLine l t)) volume (-T) T

private theorem harperRect_add {F G : ℂ→ℂ} {l r T : ℝ}
    (hF : harperRectIntegrable F l r T) (hG : harperRectIntegrable G l r T) :
    smoothCharacterPerronRectangleIntegral (fun z => F z+G z) l r T =
      smoothCharacterPerronRectangleIntegral F l r T +
      smoothCharacterPerronRectangleIntegral G l r T := by
  unfold smoothCharacterPerronRectangleIntegral
  have hb := intervalIntegral.integral_add hF.1 hG.1
  have ht := intervalIntegral.integral_add hF.2.1 hG.2.1
  have hr := intervalIntegral.integral_add hF.2.2.1 hG.2.2.1
  have hl := intervalIntegral.integral_add hF.2.2.2 hG.2.2.2
  simp only [harperLine] at hb ht hr hl
  rw [hb,ht,hr,hl]
  ring

private theorem harperRectInt_add {F G : ℂ→ℂ} {l r T : ℝ}
    (hF : harperRectIntegrable F l r T) (hG : harperRectIntegrable G l r T) :
    harperRectIntegrable (fun z => F z+G z) l r T :=
  ⟨hF.1.add hG.1,hF.2.1.add hG.2.1,hF.2.2.1.add hG.2.2.1,hF.2.2.2.add hG.2.2.2⟩

private theorem harperRect_sum {ι : Type*} (S : Finset ι) (F : ι→ℂ→ℂ) {l r T : ℝ}
    (hF : ∀ k∈S, harperRectIntegrable (F k) l r T) :
    harperRectIntegrable (fun z => ∑ k ∈ S,F k z) l r T ∧
      smoothCharacterPerronRectangleIntegral (fun z => ∑ k ∈ S,F k z) l r T =
        ∑ k ∈ S,smoothCharacterPerronRectangleIntegral (F k) l r T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [harperRectIntegrable,smoothCharacterPerronRectangleIntegral]
  | @insert k S hk ih =>
    obtain ⟨hSi,hSe⟩ := ih (fun j hj => hF j (mem_insert_of_mem hj))
    have hki := hF k (mem_insert_self _ _)
    simp_rw [sum_insert hk]
    exact ⟨harperRectInt_add hki hSi,(harperRect_add hki hSi).trans
      (by rw [hSe])⟩

private theorem harperRect_continuous {F : ℂ→ℂ} {l r T : ℝ}
    (hlr : l≤r) (hT : -T≤T) {B : Set ℂ} (hF : ContinuousOn F B)
    (hH : ∀ s∈Icc l r, ∀ t∈({(-T),T}:Set ℝ), harperLine s t∈B)
    (hV : ∀ t∈Icc (-T) T, ∀ s∈({l,r}:Set ℝ), harperLine s t∈B) :
    harperRectIntegrable F l r T := by
  have h₀ (t : ℝ) (ht : t∈({(-T),T}:Set ℝ)) :
      IntervalIntegrable (fun s => F (harperLine s t)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr]
    apply hF.comp
    · exact (by unfold harperLine; fun_prop : Continuous (fun s => harperLine s t)).continuousOn
    · exact fun s hs => hH s hs t ht
  have h₁ (s : ℝ) (hs : s∈({l,r}:Set ℝ)) :
      IntervalIntegrable (fun t => F (harperLine s t)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    apply hF.comp
    · exact (by unfold harperLine; fun_prop : Continuous (fun t => harperLine s t)).continuousOn
    · exact fun t ht => hV t ht s hs
  exact ⟨h₀ (-T) (by simp),h₀ T (by simp),h₁ r (by simp),h₁ l (by simp)⟩

private theorem harperRect_congr {F G : ℂ→ℂ} {l r T : ℝ}
    (hlr : l≤r) (hT : -T≤T)
    (hH : ∀ s∈Icc l r, ∀ t∈({(-T),T}:Set ℝ), F (harperLine s t)=G (harperLine s t))
    (hV : ∀ t∈Icc (-T) T, ∀ s∈({l,r}:Set ℝ), F (harperLine s t)=G (harperLine s t)) :
    smoothCharacterPerronRectangleIntegral F l r T =
      smoothCharacterPerronRectangleIntegral G l r T := by
  have hh (t : ℝ) (ht : t∈({(-T),T}:Set ℝ)) :
      (∫ s in l..r,F (harperLine s t))= ∫ s in l..r,G (harperLine s t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hlr] at hs
    exact hH s hs t ht
  have hv (s : ℝ) (hs : s∈({l,r}:Set ℝ)) :
      (∫ t in -T..T,F (harperLine s t))= ∫ t in -T..T,G (harperLine s t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact hV t ht s hs
  unfold smoothCharacterPerronRectangleIntegral
  simp only [harperLine] at hh hv
  rw [hh (-T) (by simp),hh T (by simp),hv r (by simp),hv l (by simp)]

private theorem harperRect_pole_integrable {l r T : ℝ} (hlr : l≤r) (hT : -T≤T)
    {w : ℂ} (hl : l<w.re) (hr : w.re<r) (hb : -T<w.im) (ht : w.im<T) (c : ℂ) :
    harperRectIntegrable (fun z => c/(z-w)) l r T := by
  apply harperRect_continuous hlr hT (B:={z | z≠w})
  · exact continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.mpr hz)
  · intro s _ t ht' he
    have hi := congrArg Complex.im he
    rw [harperLine_im] at hi
    rcases (show t= -T ∨ t=T by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht') with h | h
    · linarith
    · linarith
  · intro t _ s hs he
    have hre := congrArg Complex.re he
    rw [harperLine_re] at hre
    rcases (show s=l ∨ s=r by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hs) with h | h
    · linarith
    · linarith

/-- The true finite right-to-left contour shift is precisely the sum of
the actual interior residues, with the positive counterclockwise
rectangle orientation. The boundary must avoid the actual zeros. -/
theorem smoothHarperShiftedMangoldt_contour_zero_sum {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive) (hχ : χ≠1) (x : ℝ)
    {τ l r T : ℝ} (hτ : τ≠0) (hl : l<0) (hr : 0<r) (hT : 0<T)
    (hBoundary : ∀ w : ℂ, w.re∈Icc l r → w.im∈Icc (-T) T →
      χ.LFunction (w+(τ:ℂ)*Complex.I)=0 →
      w.re∈Ioo l r ∧ w.im∈Ioo (-T) T) :
    let F (z : ℂ) := Complex.exp (z*(log x:ℂ))*
      smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z
    ∃ S : Finset ℂ,
      (∀ z, z∈S ↔ z.re∈Icc l r ∧ z.im∈Icc (-T) T ∧
        χ.LFunction (z+(τ:ℂ)*Complex.I)=0) ∧
      smoothCharacterPerronRectangleIntegral F l r T =
        (2:ℂ)*(π:ℂ)*Complex.I*
          ((∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
              Complex.exp (w*(log x:ℂ))/w))+
             smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I)) := by
  let F (z : ℂ) := Complex.exp (z*(log x:ℂ))*
    smoothCharacterMangoldtLogDerivative χ (z+(τ:ℂ)*Complex.I)/z
  have hGeom (w : ℂ) (hRe : w.re∈Ioo l r) (hIm : w.im∈Ioo (-T) T) (c : ℂ) :
      smoothCharacterPerronRectangleIntegral (fun z => c/(z-w)) l r T =
        (2:ℂ)*(π:ℂ)*Complex.I*c :=
    smoothCharacterPerronRectangle_simple_pole_integral hRe.1 hRe.2 hIm.1 hIm.2 c
  let K := (Icc l r ×ℂ Icc (-T) T)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK₀ : (0:ℂ)∈K := by
    apply Complex.mem_reProdIm.mpr
    simp only [Complex.zero_re,Complex.zero_im,Set.mem_Icc]
    exact ⟨⟨hl.le,hr.le⟩,⟨by linarith,hT.le⟩⟩
  let B := smoothCharacterMangoldtLogDerivative χ ((τ:ℂ)*Complex.I)
  let A (w : ℂ) := -((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*Complex.I):ℕ):ℂ)*
    Complex.exp (w*(log x:ℂ))/w
  obtain ⟨S,hS,R,hR,hEq⟩ := smoothHarperShiftedMangoldt_finite_zero_and_kernel_removal χ hp hχ x hτ hK
  let G (z : ℂ) := ∑ w ∈ S,A w/(z-w)
  let P (z : ℂ) := B/(z-0)
  have hlr : l≤r := by linarith
  have hTT : -T≤T := by linarith
  have hwIn (w : ℂ) (hw : w∈S) : w.re∈Ioo l r ∧ w.im∈Ioo (-T) T := by
    obtain ⟨hK',hL⟩ := (hS w).mp hw
    exact hBoundary w (Complex.mem_reProdIm.mp hK').1 (Complex.mem_reProdIm.mp hK').2 hL
  have hRI : harperRectIntegrable R l r T := by
    apply harperRect_continuous hlr hTT (hR.continuousOn)
    · intro s hs t ht
      have ht' : t∈Icc (-T) T := by
        rcases (show t= -T ∨ t=T by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with h | h
        · exact h.symm ▸ left_mem_Icc.mpr hTT
        · exact h.symm ▸ right_mem_Icc.mpr hTT
      exact Complex.mem_reProdIm.mpr ⟨by simpa only [harperLine_re] using hs,
        by simpa only [harperLine_im] using ht'⟩
    · intro t ht s hs
      have hs' : s∈Icc l r := by
        rcases (show s=l ∨ s=r by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hs) with h | h
        · exact h.symm ▸ left_mem_Icc.mpr hlr
        · exact h.symm ▸ right_mem_Icc.mpr hlr
      exact Complex.mem_reProdIm.mpr ⟨by simpa only [harperLine_re] using hs',
        by simpa only [harperLine_im] using ht⟩
  have hR₀ : smoothCharacterPerronRectangleIntegral R l r T=0 := by
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn R
      (⟨l,-T⟩:ℂ) (⟨r,T⟩:ℂ)
    simpa only [smoothCharacterPerronRectangleIntegral,smul_eq_mul] using
      H (by simpa only [uIcc_of_le hlr,uIcc_of_le hTT] using hR.differentiableOn)
  have hG := harperRect_sum S (fun w z => A w/(z-w))
    (fun w hw => harperRect_pole_integrable hlr hTT
      (hwIn w hw).1.1 (hwIn w hw).1.2 (hwIn w hw).2.1 (hwIn w hw).2.2 (A w))
  have hw₀ : (0:ℂ).re∈Ioo l r ∧ (0:ℂ).im∈Ioo (-T) T := by
    simp only [Complex.zero_re,Complex.zero_im,Set.mem_Ioo]
    exact ⟨⟨hl,hr⟩,⟨by linarith,hT⟩⟩
  have hPI : harperRectIntegrable P l r T :=
    harperRect_pole_integrable hlr hTT hw₀.1.1 hw₀.1.2 hw₀.2.1 hw₀.2.2 B
  have hEq' (z : ℂ) (hz : z∈K) (hzNot : ¬(z.re∈Ioo l r ∧ z.im∈Ioo (-T) T)) :
      F z=G z+P z+R z := by
    have hZ : z≠0 := fun h => hzNot (h.symm ▸ hw₀)
    have hZ' : z∉S := fun h => hzNot (hwIn z h)
    simpa only [F,G,P,B,A,sub_zero,ite_eq_left hK₀] using hEq z hz hZ' hZ
  have hFG : smoothCharacterPerronRectangleIntegral F l r T =
      smoothCharacterPerronRectangleIntegral (fun z => G z+P z+R z) l r T := by
    apply harperRect_congr hlr hTT
    · intro s hs t ht
      have ht' : t= -T ∨ t=T := by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht
      apply hEq'
      · apply Complex.mem_reProdIm.mpr
        rw [harperLine_re,harperLine_im]
        rcases ht' with h | h
        · exact ⟨hs,h.symm ▸ left_mem_Icc.mpr hTT⟩
        · exact ⟨hs,h.symm ▸ right_mem_Icc.mpr hTT⟩
      · rw [harperLine_re,harperLine_im]
        rcases ht' with h | h <;> rw [h] <;> simp
    · intro t ht s hs
      have hs' : s=l ∨ s=r := by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hs
      apply hEq'
      · apply Complex.mem_reProdIm.mpr
        rw [harperLine_re,harperLine_im]
        rcases hs' with h | h
        · exact ⟨h.symm ▸ left_mem_Icc.mpr hlr,ht⟩
        · exact ⟨h.symm ▸ right_mem_Icc.mpr hlr,ht⟩
      · rw [harperLine_re,harperLine_im]
        rcases hs' with h | h <;> rw [h] <;> simp
  refine ⟨S,fun z => by rw [hS,Complex.mem_reProdIm,and_assoc],?_⟩
  change smoothCharacterPerronRectangleIntegral F l r T=
    (2:ℂ)*(π:ℂ)*Complex.I*((∑ w ∈ S,A w)+B)
  rw [hFG,harperRect_add (harperRectInt_add hG.1 hPI) hRI,hR₀,add_zero,
    harperRect_add hG.1 hPI,show smoothCharacterPerronRectangleIntegral G l r T =
      ∑ w ∈ S,smoothCharacterPerronRectangleIntegral (fun z => A w/(z-w)) l r T from hG.2]
  rw [show smoothCharacterPerronRectangleIntegral P l r T = _ from hGeom 0 hw₀.1 hw₀.2 B,
    mul_add]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun w hw => hGeom w (hwIn w hw).1 (hwIn w hw).2 (A w))

end
end Patience.Sharp
