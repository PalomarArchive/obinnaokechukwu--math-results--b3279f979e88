module
public import Patience.ButsonMajorHarperTZConclusions
public import Patience.ButsonMinorPointCharacterPublicRealGap

/-! # Sharp conclusions with only the actual density input

The separate verified public primitive real-zero gap discharges
that input to the common contour proof. No ordinary zero-free
region, smooth-count estimate or sharp-rate result is assumed here. -/

@[expose] public section
namespace Patience.Sharp
open Filter
open scoped Topology

private theorem exists_smoothHarperPrimitiveRealGap :
    ∃ g : ℝ, 0<g ∧ SmoothHarperPrimitiveRealGap g :=
  smoothHarper_primitive_real_gap_public

/-- Actual H=2001 contour, conditional only on literal primitive
log-free zero density. -/
theorem smoothHarper_cutoff2001_contour_of_density {D E : ℝ} (hD : 0<D) (hE : 0<E)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) :
    ∀ᶠ κ : ℕ in atTop, 120000000≤κ ∧ 36028000*E≤(κ:ℝ) ∧
      ∃ C : ℝ, 0<C ∧ SmoothMomentNonprincipalContour κ C := by
  obtain ⟨g,hg,hGap⟩ := exists_smoothHarperPrimitiveRealGap
  exact smoothHarper_cutoff2001_contour_of_density_and_gap hD hE hg hDensity hGap

/-- The two analytic conclusions and seven sharp rates, with only
the actual generic source density assumption. -/
theorem smoothHarper_sharp_conclusions_of_density {D E : ℝ} (hD : 0<D) (hE : 0<E)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) :
    ∀ C : ℝ, 0<C → SmoothHarperSharpConclusions C := by
  obtain ⟨g,hg,hGap⟩ := exists_smoothHarperPrimitiveRealGap
  exact smoothHarper_sharp_conclusions_of_density_and_gap hD hE hg hDensity hGap

/-- Actual ternary friability and logarithmically short available
orders from the single generic density input. -/
theorem smoothHarper_ternaryFriable_shortOrders_of_density {D E : ℝ} (hD : 0<D) (hE : 0<E)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) : TernaryFriable ∧ ShortOrders := by
  obtain ⟨g,hg,hGap⟩ := exists_smoothHarperPrimitiveRealGap
  exact smoothHarper_ternaryFriable_shortOrders_of_density_and_gap hD hE hg hDensity hGap

/-- The sharp conclusions under the literal Thorner–Zaman source
condition, with no separate primitive real-gap premise. -/
theorem smoothHarper_sharp_conclusions_of_tz (hTZ : sourceTZPrimitiveDensity127) :
    ∀ C : ℝ, 0<C → SmoothHarperSharpConclusions C := by
  obtain ⟨g,hg,hGap⟩ := exists_smoothHarperPrimitiveRealGap
  exact smoothHarper_sharp_conclusions_of_tz_and_gap hg hTZ hGap

end Patience.Sharp
