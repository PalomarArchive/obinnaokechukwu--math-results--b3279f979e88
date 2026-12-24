module
public import Patience.ButsonMinorPointCharacterExceptionalRectangle
public import Patience.ButsonMinorMomentRectanglePole

/-! # Actual finite exceptional-zero shift in the ordinary Perron contour

Montgomery–Vaughan, ch. 11 §11.3: one real simple pole is crossed.
The two horizontal sides remain exactly in the equation. Hypotheses
give actual rectangle zero geometry; their proof and estimates on the
shifted three sides are not asserted here.
-/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set MeasureTheory
noncomputable section

/-- Actual unnormalised signed Mangoldt Perron integrand. -/
def smoothCharacterMangoldtIntegrand {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*(Real.log x:ℂ))*smoothCharacterMangoldtLogDerivative χ s/s

private theorem mangoldtIntegrand_continuousAt {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {s : ℂ}
    (hL : χ.LFunction s≠0) (hs : s≠0) :
    ContinuousAt (smoothCharacterMangoldtIntegrand χ x) s := by
  have hD := DirichletCharacter.differentiable_LFunction hχ
  have hExp : ContinuousAt (fun z : ℂ => Complex.exp (z*(Real.log x:ℂ))) s := by fun_prop
  exact (hExp.mul ((hD.deriv.continuous.continuousAt.neg).div hD.continuous.continuousAt hL)).div continuousAt_id hs

/-- Source simple-pole contribution for the signed Mangoldt integrand
over the actual positively oriented rectangle. -/
theorem smoothCharacterMangoldtRectangle_exceptional_residue {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {l r β T : ℝ}
    (hl : 0<l) (hlβ : l<β) (hβr : β<r) (hT : 0<T)
    (hZ : χ.LFunction (β:ℂ)=0) (hβ : deriv χ.LFunction (β:ℂ)≠0)
    (hNo : ∀ s : ℂ, s.re∈Icc l r → s.im∈Icc (-T) T →
      s=(β:ℂ) ∨ χ.LFunction s≠0) :
    smoothCharacterPerronRectangleIntegral (smoothCharacterMangoldtIntegrand χ x) l r T =
      (2:ℂ)*(π:ℂ)*Complex.I*smoothCharacterPerronPoleNumerator x (β:ℂ) := by
  let F := smoothCharacterMangoldtIntegrand χ x
  let c := smoothCharacterPerronPoleNumerator x (β:ℂ)
  let P (s : ℂ) := c/(s-(β:ℂ))
  have hlr : l≤r := (hlβ.trans hβr).le
  have hT' : -T≤T := by linarith
  have hConst (s : ℂ) (hr : s.re∈Icc l r) (hi : s.im∈Icc (-T) T)
      (hβ' : s≠(β:ℂ)) : ContinuousAt F s ∧ ContinuousAt P s := by
    have hz : s≠0 := fun h => (hl.trans_le hr.1).ne' (by simp [h])
    exact ⟨mangoldtIntegrand_continuousAt χ hχ x ((hNo s hr hi).resolve_left hβ') hz,
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hβ')⟩
  have hH (b : ℝ) (hb : b∈Icc (-T) T) (hb₀ : b≠0) :
      (∫ s in l..r, (F-P) ((s:ℂ)+(b:ℂ)*Complex.I)) =
        (∫ s in l..r, F ((s:ℂ)+(b:ℂ)*Complex.I)) -
         ∫ s in l..r, P ((s:ℂ)+(b:ℂ)*Complex.I) := by
    let L (s : ℝ) := (s:ℂ)+(b:ℂ)*Complex.I
    have hc : Continuous L := by unfold L; fun_prop
    have hf (s : ℝ) (hs : s∈uIcc l r) : ContinuousAt F (L s) ∧ ContinuousAt P (L s) := by
      rw [uIcc_of_le hlr] at hs
      apply hConst
      · simpa [L,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im] using hs
      · simpa [L] using hb
      · intro h
        exact hb₀ (by simpa [L] using congrArg Complex.im h)
    have hFc : ContinuousOn (F ∘ L) (uIcc l r) := fun s hs =>
      ((hf s hs).1.comp hc.continuousAt).continuousWithinAt
    have hPc : ContinuousOn (P ∘ L) (uIcc l r) := fun s hs =>
      ((hf s hs).2.comp hc.continuousAt).continuousWithinAt
    exact intervalIntegral.integral_sub hFc.intervalIntegrable hPc.intervalIntegrable
  have hV (b : ℝ) (hb : b∈Icc l r) (hbβ : b≠β) :
      (∫ t in -T..T, (F-P) ((b:ℂ)+(t:ℂ)*Complex.I)) =
        (∫ t in -T..T, F ((b:ℂ)+(t:ℂ)*Complex.I)) -
         ∫ t in -T..T, P ((b:ℂ)+(t:ℂ)*Complex.I) := by
    let L (t : ℝ) := (b:ℂ)+(t:ℂ)*Complex.I
    have hc : Continuous L := by unfold L; fun_prop
    have hf (t : ℝ) (ht : t∈uIcc (-T) T) : ContinuousAt F (L t) ∧ ContinuousAt P (L t) := by
      rw [uIcc_of_le hT'] at ht
      apply hConst (L t)
      · simpa [L] using hb
      · simpa [L] using ht
      · intro h
        exact hbβ (by simpa [L] using congrArg Complex.re h)
    have hFc : ContinuousOn (F ∘ L) (uIcc (-T) T) := fun t ht =>
      ((hf t ht).1.comp hc.continuousAt).continuousWithinAt
    have hPc : ContinuousOn (P ∘ L) (uIcc (-T) T) := fun t ht =>
      ((hf t ht).2.comp hc.continuousAt).continuousWithinAt
    exact intervalIntegral.integral_sub hFc.intervalIntegrable hPc.intervalIntegrable
  have hSub : smoothCharacterPerronRectangleIntegral (F-P) l r T =
      smoothCharacterPerronRectangleIntegral F l r T -
        smoothCharacterPerronRectangleIntegral P l r T := by
    unfold smoothCharacterPerronRectangleIntegral
    rw [hH (-T) ⟨le_rfl,hT'⟩ (by linarith),hH T ⟨hT',le_rfl⟩ hT.ne',
      hV r ⟨hlr,le_rfl⟩ hβr.ne',hV l ⟨le_rfl,hlr⟩ hlβ.ne]
    ring
  have h0 : smoothCharacterPerronRectangleIntegral (F-P) l r T=0 :=
    smoothCharacterPerronRectangle_exceptional_regular_zero χ hχ x hl hlβ hβr hT hZ hβ hNo
  have hp : smoothCharacterPerronRectangleIntegral P l r T=(2:ℂ)*(π:ℂ)*Complex.I*c :=
    smoothCharacterPerronRectangle_simple_pole_integral
      (w:=(β:ℂ)) (by simpa using hlβ) (by simpa using hβr)
      (by simpa using (show -T<0 by linarith)) (by simpa using hT) c
  change smoothCharacterPerronRectangleIntegral F l r T=_
  rw [← hp]
  exact sub_eq_zero.mp (hSub.symm.trans h0)

/-- Literal initial contour equals the actual residue plus the shifted
vertical contour and the oriented horizontal correction. -/
theorem smoothCharacterMangoldtContour_exceptional_shift {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {l r β T : ℝ}
    (hl : 0<l) (hlβ : l<β) (hβr : β<r) (hT : 0<T)
    (hZ : χ.LFunction (β:ℂ)=0) (hβ : deriv χ.LFunction (β:ℂ)≠0)
    (hNo : ∀ s : ℂ, s.re∈Icc l r → s.im∈Icc (-T) T →
      s=(β:ℂ) ∨ χ.LFunction s≠0) :
    smoothCharacterMangoldtContour x r T χ =
      smoothCharacterPerronPoleNumerator x (β:ℂ)+smoothCharacterMangoldtContour x l T χ+
      (2*(π:ℂ)*Complex.I)⁻¹*
        ((∫ s in l..r,smoothCharacterMangoldtIntegrand χ x ((s:ℂ)+(T:ℂ)*Complex.I)) -
          ∫ s in l..r,smoothCharacterMangoldtIntegrand χ x ((s:ℂ)+(-T:ℝ)*Complex.I)) := by
  have h := smoothCharacterMangoldtRectangle_exceptional_residue χ hχ x hl hlβ hβr hT hZ hβ hNo
  let F := smoothCharacterMangoldtIntegrand χ x
  let P := smoothCharacterPerronPoleNumerator x (β:ℂ)
  let A := ∫ s in l..r,F ((s:ℂ)+(-T:ℝ)*Complex.I)
  let B := ∫ s in l..r,F ((s:ℂ)+(T:ℂ)*Complex.I)
  let U := ∫ t in -T..T,F ((r:ℂ)+(t:ℂ)*Complex.I)
  let V := ∫ t in -T..T,F ((l:ℂ)+(t:ℂ)*Complex.I)
  have hT' : -T≤T := by linarith
  have hπ : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hE (z : ℝ) : smoothCharacterMangoldtContour x z T χ =
      (2*(π:ℂ))⁻¹*(∫ t in -T..T,F ((z:ℂ)+(t:ℂ)*Complex.I)) := by
    unfold smoothCharacterMangoldtContour
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT']
    rfl
  rw [hE r,hE l]
  change A-B+Complex.I*U-Complex.I*V=(2:ℂ)*(π:ℂ)*Complex.I*P at h
  change (2*(π:ℂ))⁻¹*U = P+(2*(π:ℂ))⁻¹*V+(2*(π:ℂ)*Complex.I)⁻¹*(B-A)
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have hh : U=(2*(π:ℂ))*P+V+(B-A)/Complex.I := by
    apply mul_left_cancel₀ hi
    rw [mul_add,mul_add]
    rw [show Complex.I*((B-A)/Complex.I)=B-A by field_simp]
    linear_combination h
  rw [hh]
  field_simp

end
end Patience.Sharp
