module
public import Patience.ButsonMinorPointCharacterExceptionalHolomorphic

/-! # Source exceptional rectangular contour, with the pole subtracted

The exact four sides of Montgomery–Vaughan Theorem 11.16 have zero
boundary integral after subtracting the exceptional simple pole,
conditional on the stated actual zero information on that rectangle.
This does not assert that the rectangle has only that zero.
-/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set
noncomputable section

/-- Counterclockwise rectangular integration with its actual four sides. -/
def smoothCharacterPerronRectangleIntegral (F : ℂ → ℂ) (l r T : ℝ) : ℂ :=
  (∫ s in l..r,F ((s:ℂ)+(-T:ℝ)*Complex.I)) -
  (∫ s in l..r,F ((s:ℂ)+(T:ℂ)*Complex.I)) +
  Complex.I*(∫ t in -T..T,F ((r:ℂ)+(t:ℂ)*Complex.I)) -
  Complex.I*(∫ t in -T..T,F ((l:ℂ)+(t:ℂ)*Complex.I))

/-- The literal pole-subtracted signed Perron integrand. -/
def smoothCharacterPerronPoleSubtracted {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (x : ℝ) (β s : ℂ) : ℂ :=
  Complex.exp (s*(Real.log x:ℂ))*smoothCharacterMangoldtLogDerivative χ s/s -
    smoothCharacterPerronPoleNumerator x β/(s-β)

/-- Exact exceptional contour reduction when there is one simple zero
strictly inside the actual rectangle. What remains is the integral of
the actual scalar simple-pole term and quantitative estimates on the
three shifted sides. -/
theorem smoothCharacterPerronRectangle_exceptional_regular_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (x : ℝ) {l r β T : ℝ}
    (hl : 0<l) (hlβ : l<β) (hβr : β<r) (hT : 0<T)
    (hZ : χ.LFunction (β:ℂ)=0) (hβ : deriv χ.LFunction (β:ℂ)≠0)
    (hNo : ∀ s : ℂ, s.re∈Icc l r → s.im∈Icc (-T) T →
      s=(β:ℂ) ∨ χ.LFunction s≠0) :
    smoothCharacterPerronRectangleIntegral (smoothCharacterPerronPoleSubtracted χ x β) l r T=0 := by
  let G := smoothCharacterPerronRegular χ x (β:ℂ)
  let F := smoothCharacterPerronPoleSubtracted χ x (β:ℂ)
  have hlr : l≤r := (hlβ.trans hβr).le
  have hT' : -T≤T := by linarith
  have hG : DifferentiableOn ℂ G (Icc l r ×ℂ Icc (-T) T) := by
    intro s hs
    have hReal := (Complex.mem_reProdIm.mp hs).1
    have hImag := (Complex.mem_reProdIm.mp hs).2
    have hZ₀ : s≠0 := fun h => (hl.trans_le hReal.1).ne' (by simp [h])
    have hh := smoothCharacterPerronRegular_analytic χ hχ x hZ hβ hZ₀ (hNo s hReal hImag)
    exact hh.differentiableAt.differentiableWithinAt
  have hRect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (⟨l,-T⟩:ℂ) (⟨r,T⟩:ℂ) (by simpa only [uIcc_of_le hlr,uIcc_of_le hT'] using hG)
  have hCG : smoothCharacterPerronRectangleIntegral G l r T=0 := by
    simpa only [smoothCharacterPerronRectangleIntegral,smul_eq_mul] using hRect
  have hE (s : ℂ) (hs₁ : s.re∈Icc l r) (hs₂ : s.im∈Icc (-T) T) (hsβ : s≠(β:ℂ)) :
      F s=G s := by
    have hMis := (hNo s hs₁ hs₂).resolve_left hsβ
    unfold F smoothCharacterPerronPoleSubtracted
    rw [smoothCharacterPerronIntegrand_split χ hχ x hZ hsβ hMis,add_sub_cancel_left]
  have hH (b : ℝ) (hb : b∈Icc (-T) T) (hb₀ : b≠0) :
      (∫ s in l..r,F ((s:ℂ)+(b:ℂ)*Complex.I)) =
      ∫ s in l..r,G ((s:ℂ)+(b:ℂ)*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hlr] at hs
    apply hE
    · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] using hs
    · simpa using hb
    · intro h
      exact hb₀ (by simpa using congrArg Complex.im h)
  have hV (b : ℝ) (hb : b∈Icc l r) (hbβ : b≠β) :
      (∫ t in -T..T,F ((b:ℂ)+(t:ℂ)*Complex.I)) =
      ∫ t in -T..T,G ((b:ℂ)+(t:ℂ)*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT'] at ht
    apply hE
    · simpa using hb
    · simpa using ht
    · intro h
      exact hbβ (by simpa using congrArg Complex.re h)
  change smoothCharacterPerronRectangleIntegral F l r T=0
  unfold smoothCharacterPerronRectangleIntegral
  rw [hH (-T) ⟨le_rfl,hT'⟩ (by linarith),hH T ⟨hT',le_rfl⟩ hT.ne',
    hV r ⟨hlr,le_rfl⟩ hβr.ne',hV l ⟨le_rfl,hlr⟩ hlβ.ne]
  exact hCG

end
end Patience.Sharp
