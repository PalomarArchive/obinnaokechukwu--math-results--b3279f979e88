module
public import Patience.SharpExternal
public import Patience.UpperFairSharp
public import Patience.EqualizerVotingSharp
public import Patience.NashBimatrix

/-! # Sharp application bounds at the same additive-number-theory boundary -/
@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

theorem fair_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log (Fair.F q N).toReal-Fair.fairMain q N| ≤ K*√(N:ℝ)*(log (2*N))^2 ∧
      |log (Fair.R q N).toReal-Fair.fairMain q N| ≤ K*√(N:ℝ)*(log (2*N))^2 :=
  Fair.fair_sharp_logarithmic_law (short_orders_of_ternary h) hC

theorem voting_sharp_of_ternary (h : TernaryFriable) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      |log (Voting.W N:ℝ)-Upper.phi 1 N|≤C*(log (2*(N:ℝ)))^2 :=
  Voting.sharp_logarithmic_law (short_orders_of_ternary h) Primitive.primitive_input

/-- The unrestricted maximum includes every binary table pair, and the
second flag is the unique, fully mixed class with nonconstant A+B. -/
theorem bimatrix_sharp_of_ternary (h : TernaryFriable) :
    (∀ n,0<n → Bimatrix.family false n=Finset.univ) ∧
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
      |log (Bimatrix.extremum u N)-Upper.phi 1 N|≤K*(log (2*(N:ℝ)))^2 :=
  ⟨fun _ hn => Bimatrix.all_binary_games_eligible hn,
    Bimatrix.sharp_logarithmic_law (short_orders_of_ternary h) Primitive.primitive_input⟩

end Patience.Sharp
end
