module
public import Patience.ButsonMajorHarperPublicGapConclusions
public import Patience.ButsonMinorMomentTZDensityClose
public import Patience.ButsonMajorTZFineDensity

/-! The actual log-free density theorem discharges the final analytic
premise in the H=2001 contour and sharp Patience rates. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

/-- The genuine all-range primitive log-free count, at the proved
unoptimized absolute exponent. -/
theorem smoothHarper_actual_log_free_density :
    ∃ D E : ℝ, 0<D ∧ 0<E ∧ smoothHarperPrimitiveLogFreeDensity D E := by
  obtain ⟨D,E,hD,hE,hFine⟩ := smoothTZ_fine_density
  exact source_tz_full_density_of_fine hD hE hFine

/-- An actual common nonprincipal contour holds on sufficiently
large cutoff exponents, with the exact verified generic threshold. -/
theorem smoothHarper_cutoff2001_contour_verified :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ κ : ℕ in atTop,
      120000000≤κ ∧ 36028000*E≤(κ:ℝ) ∧
        ∃ C : ℝ, 0<C ∧ SmoothMomentNonprincipalContour κ C := by
  obtain ⟨D,E,hD,hE,h⟩ := smoothHarper_actual_log_free_density
  exact ⟨E,hE,smoothHarper_cutoff2001_contour_of_density hD hE h⟩

theorem smoothHarper_sharp_conclusions_verified :
    ∀ C : ℝ, 0<C → SmoothHarperSharpConclusions C := by
  obtain ⟨D,E,hD,hE,h⟩ := smoothHarper_actual_log_free_density
  exact smoothHarper_sharp_conclusions_of_density hD hE h

theorem smoothHarper_ternaryFriable_verified : TernaryFriable :=
  (smoothHarper_sharp_conclusions_verified 1 one_pos).ternaryFriable

theorem smoothHarper_shortOrders_verified : ShortOrders :=
  (smoothHarper_sharp_conclusions_verified 1 one_pos).shortOrders

theorem smoothHarper_prescribedRank_sharp_verified (C : ℝ) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |log (P q k m n)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2 ∧
      |log (U q k N)-Upper.phi q (N-k)| ≤ D*(log (2*(N:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified C hC).prescribedRank

theorem smoothHarper_fair_sharp_verified (C : ℝ) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log (Fair.F q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2 ∧
      |log (Fair.R q N).toReal-Fair.fairMain q N| ≤ D*√(N:ℝ)*(log (2*N))^2 :=
  (smoothHarper_sharp_conclusions_verified C hC).fair

theorem smoothHarper_bias_sharp_verified (C : ℝ) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log ((Bias.Delta q N)⁻¹)-Upper.phi q N| ≤ D*(log (2*(N:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified C hC).bias

theorem smoothHarper_voting_sharp_verified :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop,
      |log (Voting.W N:ℝ)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified 1 one_pos).voting

theorem smoothHarper_bimatrix_sharp_verified :
    (∀ n,0<n → Bimatrix.family false n=Finset.univ) ∧
      ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
        |log (Bimatrix.extremum u N)-Upper.phi 1 N|≤D*(log (2*(N:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified 1 one_pos).bimatrix

theorem smoothHarper_denominatorBits_sharp_verified (C : ℝ) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |worstDenominatorBits q n-Upper.phi q n/log 2|≤D*(log (2*(n:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified C hC).denominatorBits

theorem smoothHarper_probabilitySpread_sharp_verified (C : ℝ) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(n:ℝ)^C →
      |log (worstSpread q n)-Upper.phi q n|≤D*(log (2*(n:ℝ)))^2 :=
  (smoothHarper_sharp_conclusions_verified C hC).probabilitySpread

end Patience.Sharp
end
