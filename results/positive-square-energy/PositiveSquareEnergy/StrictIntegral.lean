module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Strict comparison of weighted phase integrals

Strict inequality at every positive parameter gives a strict integral
inequality for integrable functions, as needed for both bounds in `prop:two`.
-/

namespace PositiveSquareEnergy

open MeasureTheory Set

theorem integral_Ioi_lt_of_forall_lt {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hlt : ∀ t, 0 < t → f t < g t) :
    (∫ t in Ioi (0 : ℝ), f t) < ∫ t in Ioi (0 : ℝ), g t := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (g - f) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (sub_pos.mpr (hlt t ht)).le
  have hs : Ioi (0 : ℝ) ⊆ Function.support (g - f) :=
    fun t ht => (sub_pos.mpr (hlt t ht)).ne'
  have hp : 0 < (volume.restrict (Ioi 0)) (Function.support (g - f)) := by
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact bot_lt_top
  have h := (integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)).mpr hp
  rw [integral_sub' hg hf] at h
  exact sub_pos.mp h

end PositiveSquareEnergy
