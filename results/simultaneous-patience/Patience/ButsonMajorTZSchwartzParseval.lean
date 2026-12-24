module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Ramaré §6.1: exact finite localized Dirichlet Parseval identity

The horizontal variable is `log n / (2π)`, as in the source. This
uses actual Fourier transforms and finite Schwartz window sums; no
mean square or finite sieve inequality is assumed. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset MeasureTheory
open scoped FourierTransform
noncomputable section

/-- The finite localized translate sum from Ramaré §6.1. -/
def smoothGallagherWindow (F : SchwartzMap ℝ ℂ) (S : Finset ℕ) (a : ℕ→ℂ) : SchwartzMap ℝ ℂ :=
  ∑ n∈S, a n • F.compSubConstCLM ℂ (Real.log (n:ℝ)/(2*Real.pi))

/-- The ordinary *finite* Dirichlet polynomial at purely imaginary
argument, with the negative phase convention. -/
def smoothGallagherDirichlet (S : Finset ℕ) (a : ℕ→ℂ) (t : ℝ) : ℂ :=
  ∑ n∈S, a n*Complex.exp (((-(Real.log (n:ℝ)*t):ℝ):ℂ)*Complex.I)

private theorem gallagher_fourier_sub (F : SchwartzMap ℝ ℂ) (z t : ℝ) :
    (𝓕 (F.compSubConstCLM ℂ z)) t =
      Complex.exp (((-2*Real.pi*z*t:ℝ):ℂ)*Complex.I)*(𝓕 F) t := by
  change 𝓕 (fun x : ℝ => F (x-z)) t=
    Complex.exp (((-2*Real.pi*z*t:ℝ):ℂ)*Complex.I)*𝓕 (F : ℝ→ℂ) t
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  let g (x : ℝ) := Complex.exp (((-2*Real.pi*x*t:ℝ):ℂ)*Complex.I) • F (x-z)
  change (∫ x,g x)=_
  rw [← integral_add_right_eq_self g z]
  have he (x : ℝ) : g (x+z)=
      Complex.exp (((-2*Real.pi*z*t:ℝ):ℂ)*Complex.I) •
        (Complex.exp (((-2*Real.pi*x*t:ℝ):ℂ)*Complex.I) • F x) := by
    unfold g
    rw [add_sub_cancel_right,smul_smul,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [he]
  rw [integral_smul]
  rfl

/-- The true Fourier transform of the local sum is the original
Dirichlet polynomial multiplied by the transform of the kernel. -/
theorem smoothGallagherWindow_fourier (F : SchwartzMap ℝ ℂ) (S : Finset ℕ) (a : ℕ→ℂ) (t : ℝ) :
    (𝓕 (smoothGallagherWindow F S a)) t=(smoothGallagherDirichlet S a t)*(𝓕 F) t := by
  unfold smoothGallagherWindow smoothGallagherDirichlet
  rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum, Finset.sum_mul]
  simp only [sum_apply,SchwartzMap.fourierTransformCLM_apply,map_smul,
    smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro n hn
  have he : -2*Real.pi*(Real.log (n:ℝ)/(2*Real.pi))*t=-(Real.log (n:ℝ)*t) := by
    field_simp [Real.pi_pos.ne']
  rw [gallagher_fourier_sub,he,mul_assoc]

/-- Exact finite form of the source Parseval identity. -/
theorem smoothGallagherWindow_parseval (F : SchwartzMap ℝ ℂ) (S : Finset ℕ) (a : ℕ→ℂ) :
    (∫ t : ℝ, ‖smoothGallagherDirichlet S a t‖^2 * ‖(𝓕 F) t‖^2) =
      ∫ x : ℝ, ‖smoothGallagherWindow F S a x‖^2 := by
  have h := SchwartzMap.integral_norm_sq_fourier (smoothGallagherWindow F S a)
  simpa only [smoothGallagherWindow_fourier,norm_mul,mul_pow] using h

end
end Patience.Sharp
end
