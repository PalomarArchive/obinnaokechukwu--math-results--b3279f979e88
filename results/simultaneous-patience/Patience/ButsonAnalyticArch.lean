module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Bounds for the Archimedean factor in the three-summand case

The explicit expression is from Drappeau–Shao, Proposition 8.2, with
`k = 1` and `s = 3`. This file proves the uniform bounds for that
expression on a fixed positive compact saddle-parameter interval, not
the identification of the singular integral with the expression. -/

@[expose] public section
namespace Patience.Sharp

open Set

/-- The Gamma expression for the degree-one, three-summand Archimedean
factor of Drappeau–Shao, Proposition 8.2. -/
noncomputable def threeSmoothArchGamma (α : ℝ) : ℝ :=
  Real.Gamma (α + 1) ^ 3 / Real.Gamma (3 * α)

theorem threeSmoothArchGamma_pos {α : ℝ} (hα : 0 < α) :
    0 < threeSmoothArchGamma α :=
  div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 3)
    (Real.Gamma_pos_of_pos (by linarith))

theorem threeSmoothArchGamma_continuousOn :
    ContinuousOn threeSmoothArchGamma (Ioi 0) := by
  intro α hα
  have ha : 0 < α := hα
  have hnc : ContinuousAt (fun a : ℝ => a + 1) α := by fun_prop
  have hdc : ContinuousAt (fun a : ℝ => 3 * a) α := by fun_prop
  have hn : ContinuousAt (fun a : ℝ => Real.Gamma (a + 1)) α :=
    (Real.hasDerivAt_Gamma_of_pos (show 0 < α + 1 by linarith)).continuousAt.comp (f := fun a : ℝ => a + 1)
      hnc
  have hd : ContinuousAt (fun a : ℝ => Real.Gamma (3 * a)) α :=
    (Real.hasDerivAt_Gamma_of_pos (show 0 < 3 * α by linarith)).continuousAt.comp (f := fun a : ℝ => 3 * a)
      hdc
  exact ((hn.pow 3).div hd (Real.Gamma_pos_of_pos (show 0 < 3 * α by linarith)).ne').continuousWithinAt

/-- The explicit factor is bounded on both sides uniformly for saddle
parameters in `[a, 1]`, with a strictly positive lower bound. -/
theorem threeSmoothArchGamma_uniform {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ A B : ℝ, 0 < A ∧ ∀ α ∈ Icc a 1,
      A ≤ threeSmoothArchGamma α ∧ threeSmoothArchGamma α ≤ B := by
  have hcont : ContinuousOn threeSmoothArchGamma (Icc a 1) :=
    threeSmoothArchGamma_continuousOn.mono fun _ hx => ha.trans_le hx.1
  obtain ⟨x, hx, hxmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha₁) hcont
  obtain ⟨y, _, hymax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha₁) hcont
  exact ⟨threeSmoothArchGamma x, threeSmoothArchGamma y,
    threeSmoothArchGamma_pos (ha.trans_le hx.1), fun _ hα => ⟨hxmin hα, hymax hα⟩⟩

end Patience.Sharp
