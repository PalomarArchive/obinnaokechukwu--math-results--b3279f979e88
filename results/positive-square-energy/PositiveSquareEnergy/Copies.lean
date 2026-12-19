module

public import PositiveSquareEnergy.AdjoinCopies
public import PositiveSquareEnergy.CutPhase
public import PositiveSquareEnergy.CutMass

@[expose] public section

/-!
# A fixed retained realization for the cut comparison

Adjoin the two copies once, before choosing a positive parameter. The phase
comparison in `eq:cutphase` and the cost subtraction in `eq:difference`
then hold for that same realization.
-/

namespace PositiveSquareEnergy.Realization

open MeasureTheory Real
open Set (Ioi)

variable {V : Type*} {G : SimpleGraph V} {u : V} {U : Finset V}
  [Fintype V] [DecidableEq V] (R : Realization G) (h : CutSide G u U)

/-- Equation `eq:difference` for any retained realization with the original base weights. -/
theorem cost_sub_cost_cut
    (T : Realization (G.induce (↑(Finset.univ \ U) : Set V)))
    (hT : T.base = R.base.submatrix Subtype.val Subtype.val) :
    R.cost - T.cost = (R.cutSeparated h).baseWeight - 2 / π *
      ∫ t in Ioi (0 : ℝ), t * (phase R.matrix R.hermitian t - phase T.matrix T.hermitian t) := by
  have hm := R.baseWeight_cut h T hT
  rw [R.cost_eq_baseWeight_sub_integral, T.cost_eq_baseWeight_sub_integral, hm]
  simp_rw [mul_sub]
  rw [integral_sub R.integrableOn_mul_phase T.integrableOn_mul_phase]
  ring

/-- The fixed witness in `lem:copies` satisfies both the phase and cost comparisons. -/
theorem copies (hb : (G.induce (U : Set V)).IsBipartite) :
    ∃ T : Realization (G.induce (↑(Finset.univ \ U) : Set V)),
      T.base = R.base.submatrix Subtype.val Subtype.val ∧
      (∀ t, 0 < t → phase R.matrix R.hermitian t - phase T.matrix T.hermitian t ≤
        max (rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t).im 0 /
          (t + (rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t).re)) ∧
      R.cost - T.cost = (R.cutSeparated h).baseWeight - 2 / π *
        ∫ t in Ioi (0 : ℝ), t * (phase R.matrix R.hermitian t - phase T.matrix T.hermitian t) := by
  obtain ⟨c, hc⟩ := R.cutInterior_coloring U hb
  let T := (R.cutRetained U).adjoinCopies ⟨u, h.mem_exterior⟩ (R.cutInteriorMatrix U)
    (R.cutInteriorMatrix_hermitian U) (R.cutColumn u U) c hc
  have hT : T.base = R.base.submatrix Subtype.val Subtype.val := by
    unfold T
    rw [adjoinCopies_base]
    exact R.cutRetained_base U
  refine ⟨T, hT, ?_, R.cost_sub_cost_cut h T hT⟩
  intro t ht
  exact phase_sub_phase_copies_le R.matrix R.hermitian T.matrix T.hermitian
    (R.cutExteriorMatrix U) (R.cutExteriorMatrix_hermitian U) (R.cutRoot h)
    (R.cutExteriorMatrix_root h) (R.cutInteriorMatrix U) (R.cutInteriorMatrix_hermitian U)
    (R.cutColumn u U) c hc (R.cutEquiv U) (R.matrix_cutBlocks h) (Equiv.refl _) rfl ht

end PositiveSquareEnergy.Realization
