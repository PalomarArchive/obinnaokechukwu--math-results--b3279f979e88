module
public import Patience.ButsonMajorHarperShiftedTruncation
public import Patience.ButsonMinorPointCharacterMangoldtQuant

/-! # Quantitative right-line truncation in Harper Appendix A.1

The true shifted Mangoldt prefix uses weights χ(n)n^(-iτ).
The ordinate has modulus one and leaves the ordinary positive
Λ error envelope unchanged. No displaced-side or zero error. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

theorem smoothHarperShiftedMangoldtContour_quantitative_error {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (τ : ℝ) {x a T : ℝ}
    (hx : 1≤x) (ha : 1<a) (haU : a≤2) (hT : 0<T) :
    ‖smoothHarperShiftedMangoldtContour x a T τ χ-
      smoothCharacterMangoldtMoment x χ ((τ:ℂ)*Complex.I)‖ ≤
      2*x^a*(T*log 2)⁻¹*(a*(log 4+4)/(a-1))+
        (8*log (2*x))*(2+2*(2*x/T)*(1+log (2*x))) :=
  (smoothHarperShiftedMangoldtContour_count_error χ τ (zero_lt_one.trans_le hx) ha hT).trans
    (smoothMangoldtPerron_positive_envelope hx ha haU hT)

end
end Patience.Sharp
