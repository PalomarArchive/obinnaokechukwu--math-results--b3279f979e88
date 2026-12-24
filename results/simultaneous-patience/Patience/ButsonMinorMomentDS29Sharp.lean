module
public import Patience.ButsonMinorMomentDS29Major
public import Patience.SharpExternalApplications
public import Patience.SharpDenominator
public import Patience.SharpSpread

/-! The manuscript's all-orders sharp consequences consume the
single literal H=2001 nonprincipal contour, not assumed wave or
short-order estimates. These are reductions, not a proof of the contour. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

theorem prescribed_rank_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K C : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |log (P q k m n)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2 ∧
      |log (U q k N)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2 :=
  prescribed_rank_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h) hC

theorem fair_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K C : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log (Fair.F q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2 ∧
      |log (Fair.R q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2 :=
  fair_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h) hC

theorem voting_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop,
      |log (Voting.W N:ℝ)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2 :=
  voting_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h)

theorem bimatrix_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) :
    (∀ n,0<n → Bimatrix.family false n=Finset.univ) ∧
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
      |log (Bimatrix.extremum u N)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2 :=
  bimatrix_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h)

theorem worstDenominatorBits_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K C : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-Upper.phi q n/log 2|≤D*(log (2*(n:ℝ)))^2 :=
  worstDenominatorBits_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h) hC

theorem worstSpread_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K C : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (n:ℝ)^C →
      |log (worstSpread q n)-Upper.phi q n|≤D*(log (2*(n:ℝ)))^2 :=
  worstSpread_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h) hC

end Patience.Sharp
