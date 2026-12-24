module
public import Patience.PrimitiveExistence
public import Patience.ButsonShortOrders
public import Patience.ButsonSmoothCount
public import Patience.SharpRate

/-! # Sharp matrix-game estimates with only the external additive input
The primitive rectangular matrix and the normalization of Hadamard orders
are proved by the imported modules. The remaining input is an ordinary
integer sum statement, not a hypothesis on games, matrices, or their costs. -/
@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology

/-- Every sufficiently large integer is a sum of three positive integers
with prime divisors at most a fixed power of its logarithm. The same
exponent works for all targets, not only a subsequence. -/
def TernaryFriable : Prop :=
  ∃ κ n₀ : ℕ, ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀

theorem short_orders_of_ternary (h : TernaryFriable) : ShortOrders := by
  obtain ⟨_,_,h⟩ := h
  exact shortOrders_of_threeLogSmooth h

/-- The degree-one, three-summand positive main term, if supplied with
its uniform error estimates, is sufficient. No estimate is postulated. -/
theorem ternary_of_count_asymptotic (κ : ℕ) (arch arith err : ℕ→ℝ)
    (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (lo : ∀ᶠ n in atTop, A≤arch n ∧ B≤arith n)
    (he : Tendsto err atTop (𝓝 0))
    (hc : ∀ᶠ n : ℕ in atTop,
      let y := (log (n:ℝ))^κ
      ((smoothTriples n y).card:ℝ) = ((friables n y).card:ℝ)^3/(n:ℝ)*(arch n*arith n+err n)) :
    TernaryFriable :=
  ⟨κ,threeLogSmooth_of_representation_formula κ arch arith err A B hA hB lo he hc⟩

theorem prescribed_rank_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |log (P q k m n)-Upper.phi q (N-k)| ≤ K*(log (2*(N:ℝ)))^2 ∧
      |log (U q k N)-Upper.phi q (N-k)| ≤ K*(log (2*(N:ℝ)))^2 :=
  prescribed_rank_sharp_of_inputs (short_orders_of_ternary h) Primitive.primitive_input hC

end Patience.Sharp
end
