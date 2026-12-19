module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimizing the local deletion trial

In the forest case of `lem:both`, the coefficient of the edge count has a
unique maximum on the nonnegative ray.
-/

namespace PositiveSquareEnergy

/-- The local trial coefficient is at most four thirds, with equality only at one third. -/
theorem trialCoefficient_le_and_eq_iff {h : ℝ} (_hh : 0 ≤ h) :
    (1 + h) ^ 2 - 4 * h ^ 2 ≤ 4 / 3 ∧
    ((1 + h) ^ 2 - 4 * h ^ 2 = 4 / 3 ↔ h = 1 / 3) := by
  have deficit : 4 / 3 - ((1 + h) ^ 2 - 4 * h ^ 2) = 3 * (h - 1 / 3) ^ 2 := by ring
  refine ⟨by linarith only [deficit, sq_nonneg (h - 1 / 3)], ?_⟩
  constructor
  · intro he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he, deficit]))
  · rintro rfl
    norm_num

/-- The maximum in the proof of `lem:both` is attained on the allowed ray. -/
theorem isGreatest_trialCoefficient :
    IsGreatest ((fun h : ℝ => (1 + h) ^ 2 - 4 * h ^ 2) '' Set.Ici 0) (4 / 3) := by
  constructor
  · exact ⟨1 / 3, by norm_num, by norm_num⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact (trialCoefficient_le_and_eq_iff hh).1

end PositiveSquareEnergy
