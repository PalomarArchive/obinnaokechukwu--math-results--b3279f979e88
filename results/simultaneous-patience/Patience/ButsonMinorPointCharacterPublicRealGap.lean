module
public import OAI.NumberTheory.SiegelZeros.Conclusions.Theorem

/-! # Public primitive real zero gap

Exact appendix input for the Harper rectangle. The underlying proof is
the Apache-licensed publicly released formalization at the pinned
OpenAI math source revision; this file makes no new zero-free claim.
-/

@[expose] public section
namespace Patience.Sharp

theorem smoothHarper_primitive_real_gap_public :
    ∃ g : ℝ, 0 < g ∧ ∀ (r : ℕ) [NeZero r], 3 ≤ r →
      ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive → ψ ≠ 1 →
      (∀ a : ZMod r, (ψ a).im = 0) →
      ∀ β : ℝ, 0 < β → β < 1 → ψ.LFunction (β : ℂ) = 0 →
        g ≤ (1 - β) * Real.log (r : ℝ) :=
  OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap

end Patience.Sharp
