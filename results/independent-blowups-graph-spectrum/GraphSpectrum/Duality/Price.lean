module

public import GraphSpectrum.Duality.Quotient

@[expose] public section

/-!
# The additive price lemma (Appendix A)

A rational price q is expressed as a/b with a,b positive naturals. The
stronger result `Duality.below_tau` returns a spectral point; forgetting its
multiplicativity and cancelling b gives exactly the required state.
-/

namespace GraphSpectrum

theorem state_below_tau {U V : Graph} (hV : Nonempty V.V)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hlt : (a : ℝ) / b < sInf (catalystRatios U V)) :
    ∃ L : Graph → ℝ, IsState L ∧
      ∀ Z : Graph, Nonempty Z.V → (a : ℝ) / b * L (V.strong Z) ≤ L (U.strong Z) := by
  obtain ⟨f,hf,h⟩ := Duality.below_tau hV ha hb hlt
  refine ⟨f, (show IsSpectral f from hf).toIsState, ?_⟩
  intro Z _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ)), mul_comm (f _)]
  exact h Z

end GraphSpectrum
