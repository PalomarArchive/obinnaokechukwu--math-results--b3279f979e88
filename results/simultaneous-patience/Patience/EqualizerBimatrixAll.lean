module
public import Patience.NashBimatrix
/-! # The extremum taken literally over every binary pair of payoff tables -/
open Matrix Finset Real Filter
open scoped Topology
namespace Patience.Bimatrix

/-- No equilibrium-existence filter occurs in this maximum. -/
@[expose] public noncomputable def allExtremum (n : ℕ) : ℝ :=
  (univ : Finset (Grid 1 n n × Grid 1 n n)).sup' univ_nonempty
    (fun p => cost (gridPayoff p.1) (gridPayoff p.2))

public theorem extremum_false_eq_all {n : ℕ} (hn : 0<n) : extremum false n=allExtremum n := by
  classical
  unfold extremum allExtremum
  simp only [all_binary_games_eligible hn,dite_eq_left univ_nonempty]

/-- Explicit finite upper bound for absolutely all pairs, with a real Nash
equilibrium witnessing the cost for each pair. -/
public theorem allExtremum_upper {n : ℕ} (hn : 0<n) :
    allExtremum n≤Upper.heightBound 1 n := (extremum_false_eq_all hn) ▸ extremum_upper false n

public theorem all_logarithmic_law (a : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      |log (allExtremum n)-Upper.phi 1 n|≤K*n/(log (2*(n:ℝ)))^a := by
  obtain ⟨K,hK,H⟩ := local_logarithmic_law a
  refine ⟨K,hK,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn hn'
  simpa only [extremum_false_eq_all hn'] using hn false

/-- Only the two named sharp matrix/order inputs remain; there is no
separate Nash existence hypothesis or restriction to an eligible family. -/
public theorem all_sharp_logarithmic_law (orders : Sharp.ShortOrders) (primitive : Sharp.PrimitiveInput) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      |log (allExtremum n)-Upper.phi 1 n|≤K*(log (2*(n:ℝ)))^2 := by
  obtain ⟨K,hK,H⟩ := sharp_logarithmic_law orders primitive
  refine ⟨K,hK,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn hn'
  simpa only [extremum_false_eq_all hn'] using hn false
end Patience.Bimatrix
