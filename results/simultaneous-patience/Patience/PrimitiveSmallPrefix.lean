module
public import Patience.PrimitiveSmallPrefixBudget
/-! # Actual small-prime losses up to the end of the binary phase -/
@[expose] public section
namespace Patience.Primitive
open FiniteLaw Finset Rates Filter
open scoped Topology
noncomputable section

def shortRemainder (h : ℕ) : ℝ := ((h:ℝ)⁻¹)^13+((h:ℝ)⁻¹)^9

/-- On good observed support, the probability of *any* prime p≤h⁶ failing
to have full column rank on the prefix through h−64 is below the small prime
budget, plus a vanishing error. No event about future wide columns is conditioned upon. -/
theorem small_prime_prefix_probability {h q : ℕ} (hr : Room h)
    (S : Fin h → Fin (sparseCount h) → Bool) (u : ℝ) (hu : 0<u) (hu' : u≤1/2)
    (hk : (2:ℝ)^44*Real.log h≤u*h) :
    (experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65)
       (by have := hr.large; omega : 0<h) u hu.le (by linarith)).prob
       (fun x => ¬badSupport (headMatrix (path q S x) (h/2)) (h/65536) ∧
         ∃ p : ℕ, p.Prime ∧ p≤h^6 ∧
           ((headMatrix (path q S x) (h-64)).map (Int.castRingHom (ZMod p))).rank < h-64) ≤
       1/1000+shortRemainder h := by
  classical
  let μ := experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65)
    (by have := hr.large; omega : 0<h) u hu.le (by linarith)
  refine (union_bound μ (smallPrimes h) (fun p x => ∃ j : ShortStage h,prefixCharge q S p (shortStage j) x) _ ?_).trans ?_
  · rintro x ⟨hg,p,hp,hsize,hrank⟩
    refine ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hsize⟩,hp⟩,?_⟩
    rcases short_loss_cover hr hp S x hg hrank with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨Sum.inl j,hj⟩
    · exact ⟨Sum.inr j,hj⟩
  · have H := sum_le_sum fun p (hp : p∈smallPrimes h) =>
      short_prime_probability (q:=q) hr (mem_filter.mp hp).2 S u hu hu' hk
    exact (H.trans (short_union_budget hr)).trans_eq (add_assoc ..)

theorem shortRemainder_tendsto : Tendsto shortRemainder atTop (𝓝 0) := by
  have hz := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  change Tendsto (fun h : ℕ => ((h:ℝ)⁻¹)^13+((h:ℝ)⁻¹)^9) atTop (𝓝 0)
  simpa using (hz.pow 13).add (hz.pow 9)

end
end Patience.Primitive
end
