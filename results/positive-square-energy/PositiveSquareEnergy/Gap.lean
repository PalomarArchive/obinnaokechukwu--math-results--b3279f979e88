module

public import PositiveSquareEnergy.NoCut
public import PositiveSquareEnergy.CycleGlue
public import PositiveSquareEnergy.TinyGluing

@[expose] public section

/-!
# The positive square energy gap

The two gluing estimates discharge the diamond and no-cut cases. The
rank exclusions give the stronger attachment result, then trivial
attachments and unit base weights give the two theorems of §1.
-/

namespace PositiveSquareEnergy

universe u

/-- The diamond example following `lem:glue`, for every labelling. -/
theorem diamondBound : DiamondBound.{u} :=
  diamondBound_of_tinyGluing tinyGluing

/-- Lemma `lem:nocut`. Every vertex deletion of a minimal counterexample is connected. -/
theorem MinimalCounterexample.deletionsConnected
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : MinimalCounterexample G) : DeletionsConnected G :=
  hm.deletionsConnected_of_gluing tinyGluing cycleGluing

/-- The strong inequality `eq:strong` for the unrestricted attachment infimum. -/
theorem strongGap : StrongGap.{u} := by
  refine strongGap_of_unicyclicBounds_of_noCut_of_diamondBound unicyclicBounds ?_ diamondBound
  intro V fv dv G da hm
  exact hm.deletionsConnected

/-- Theorem `thm:hermitian` under both hypotheses of `eq:hyp`. -/
theorem hermitianGap : HermitianGap.{u} := hermitianGap_of_strongGap strongGap

/-- Theorem `thm:ordinary` for connected simple graphs with at least n+1 edges. -/
theorem ordinaryGap : OrdinaryGap.{u} := ordinaryGap_of_hermitianGap hermitianGap

end PositiveSquareEnergy
