module
public import Patience.ButsonMajorHarperActualContour
public import Patience.ButsonMinorMomentDS29Sharp
public import Patience.ButsonMinorMomentDS29Bias

/-! # The seven sharp rates from the two literal arithmetic inputs -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

/-- The exact genuine primitive real-gap input. -/
def SmoothHarperPrimitiveRealGap (g : ℝ) : Prop :=
  ∀ (r : ℕ) [NeZero r], 3≤r → ∀ ψ : DirichletCharacter ℂ r,
    ψ.IsPrimitive → ψ≠1 → (∀ z : ZMod r, (ψ z).im=0) →
    ∀ β : ℝ, 0<β → β<1 → ψ.LFunction (β:ℂ)=0 → g≤(1-β)*Real.log (r:ℝ)

/-- Bundle of the two exact analytic conclusions and the seven existing
sharp binding statements, with no loss in their parameter ranges. -/
structure SmoothHarperSharpConclusions (C : ℝ) : Prop where
  ternaryFriable : TernaryFriable
  shortOrders : ShortOrders
  prescribedRank :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |log (P q k m n)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2 ∧
      |log (U q k N)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2
  fair :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log (Fair.F q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2 ∧
      |log (Fair.R q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2
  bias :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log ((Bias.Delta q N)⁻¹)-Upper.phi q N| ≤ D*(log (2*(N:ℝ)))^2
  voting :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop,
      |log (Voting.W N:ℝ)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2
  bimatrix :
    (∀ n,0<n → Bimatrix.family false n=Finset.univ) ∧
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
      |log (Bimatrix.extremum u N)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2
  denominatorBits :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-Upper.phi q n/log 2|≤D*(log (2*(n:ℝ)))^2
  probabilitySpread :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |log (worstSpread q n)-Upper.phi q n|≤D*(log (2*(n:ℝ)))^2

/-- Choose one eventual admissible cutoff exponent and apply exactly
the existing H=2001 contour bindings. Only the density and real-gap
inputs remain; no major-arc or moment estimate is assumed. -/
theorem smoothHarper_sharp_conclusions_of_density_and_gap {D E g : ℝ}
    (hD : 0<D) (hE : 0<E) (hg : 0<g)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) (hGap : SmoothHarperPrimitiveRealGap g) :
    ∀ C : ℝ, 0<C → SmoothHarperSharpConclusions C := by
  obtain ⟨κ,hκ,_,K,hK,hContour⟩ :=
    (smoothHarper_cutoff2001_contour_of_density_and_gap hD hE hg hDensity hGap).exists
  have hκ' : 45000≤κ := by omega
  intro C hC
  exact ⟨ternaryFriable_of_moment_nonprincipal_contour hκ' hK.le hContour,
    shortOrders_of_moment_nonprincipal_contour hκ' hK.le hContour,
    prescribed_rank_sharp_of_moment_contour hκ' hK.le hContour hC,
    fair_sharp_of_moment_contour hκ' hK.le hContour hC,
    bias_sharp_of_moment_contour hκ' hK.le hContour hC,
    voting_sharp_of_moment_contour hκ' hK.le hContour,
    bimatrix_sharp_of_moment_contour hκ' hK.le hContour,
    worstDenominatorBits_sharp_of_moment_contour hκ' hK.le hContour hC,
    worstSpread_sharp_of_moment_contour hκ' hK.le hContour hC⟩

/-- The analytic short-order conclusions need no polynomial coefficient
range parameter. -/
theorem smoothHarper_ternaryFriable_shortOrders_of_density_and_gap {D E g : ℝ}
    (hD : 0<D) (hE : 0<E) (hg : 0<g)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) (hGap : SmoothHarperPrimitiveRealGap g) :
    TernaryFriable ∧ ShortOrders := by
  have h := smoothHarper_sharp_conclusions_of_density_and_gap hD hE hg hDensity hGap 1 one_pos
  exact ⟨h.ternaryFriable,h.shortOrders⟩

end Patience.Sharp
