module
public import Patience.ButsonMinorMomentDS29Major
public import Patience.BiasSharp

/-! The all-orders least nonzero bias comparison uses the same
single literal H=2001 nonprincipal contour as the other sharp rates. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

theorem bias_sharp_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K C : ℝ} (hK : 0≤K) (h : SmoothMomentNonprincipalContour κ K) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log ((Bias.Delta q N)⁻¹)-Upper.phi q N| ≤ D*(log (2*(N:ℝ)))^2 :=
  Bias.Delta_sharp_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK h) hC

end Patience.Sharp
end
