module

public import PositiveSquareEnergy.CycleBounds

@[expose] public section

/-!
# Comparing the two bounds on rank-two deletion loss

The arithmetic is formulated over the reals. The parameter t counts deletions
that leave a long odd cycle, and Λ denotes the sum of the deletion errors.
-/

namespace PositiveSquareEnergy

/-- The three comparisons of `eq:upperloss`, including the breakpoint at n = 8. -/
theorem rank_two_upperloss {n t Λ : ℝ} (hn : 5 ≤ n) (ht : t ≤ n - 2)
    (ht' : t ≤ 2 * (n - 5)) (hu : Λ ≤ n / 16 + 2 + pentagonDeficit * t) :
    Λ / n ≤ 1 / 16 + 2 / n + pentagonDeficit * min (1 - 2 / n) (2 - 10 / n) ∧
    1 / 16 + 2 / n + pentagonDeficit * min (1 - 2 / n) (2 - 10 / n) ≤
      5 / 16 + 3 * pentagonDeficit / 4 ∧
    5 / 16 + 3 * pentagonDeficit / 4 < 63 / 128 := by
  have hp : 0 < n := by linarith
  have hd : 0 < pentagonDeficit := by linarith [one_fifth_lt_pentagonDeficit]
  have hmin : t / n ≤ min (1 - 2 / n) (2 - 10 / n) := by
    apply le_min <;> rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne'] <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · calc
      Λ / n ≤ (n / 16 + 2 + pentagonDeficit * t) / n :=
        div_le_div_of_nonneg_right hu hp.le
      _ = 1 / 16 + 2 / n + pentagonDeficit * (t / n) := by field_simp
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin hd.le)
  · by_cases h : n ≤ 8
    · apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le))
      have hδ : 0 ≤ 5 * pentagonDeficit - 1 := by linarith [one_fifth_lt_pentagonDeficit]
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr h) hδ]
    · apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le))
      have hδ : 0 ≤ 1 - pentagonDeficit := by linarith [pentagonDeficit_lt_nineteen_div_eighty]
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hδ]
  · linarith [pentagonDeficit_lt_nineteen_div_eighty]

/-- The square estimate when the edge count is n+1, with its exact remainder. -/
theorem rank_two_lowerloss {n Λ : ℝ} (hn : 5 ≤ n)
    (hl : let X := n + 1 / 16
          1 / 16 + (n - 1) * X ^ 2 / (2 * (n + 1) * (n - 2) + X) ≤ Λ) :
    n / 2 - 1 / 8 + 47 / (64 * (n - 1)) ≤ Λ ∧
    n / 2 - 1 / 8 + 1 / (2 * n) < n / 2 - 1 / 8 + 47 / (64 * (n - 1)) ∧
    n / 2 - 1 / 8 + 1 / (2 * n) = 63 * n / 128 + (n - 8) ^ 2 / (128 * n) := by
  let X := n + 1 / 16
  let Y := 2 * (n + 1) * (n - 2) + X
  have hp : 0 < n := by linarith
  have h1 : 0 < n - 1 := by linarith
  have hY : 0 < Y := by
    have h2 : 0 < n - 2 := by linarith
    unfold Y X
    positivity
  have hsq : X - Y / (4 * (n - 1)) ≤ (n - 1) * X ^ 2 / Y := by
    field_simp
    linarith only [sq_nonneg (2 * (n - 1) * X - Y)]
  refine ⟨?_, ?_, ?_⟩
  · have he : n / 2 - 1 / 8 + 47 / (64 * (n - 1)) = 1 / 16 + (X - Y / (4 * (n - 1))) := by
      unfold Y X
      field_simp
      ring
    rw [he]
    exact (add_le_add le_rfl hsq).trans hl
  · apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · field_simp
    ring

/-- At least five vertices make the rank-two loss comparisons incompatible. -/
theorem rank_two_loss_incompatible {n t Λ : ℝ} (hn : 5 ≤ n) (ht : t ≤ n - 2)
    (ht' : t ≤ 2 * (n - 5)) (hu : Λ ≤ n / 16 + 2 + pentagonDeficit * t)
    (hl : let X := n + 1 / 16
          1 / 16 + (n - 1) * X ^ 2 / (2 * (n + 1) * (n - 2) + X) ≤ Λ) :
    False := by
  obtain ⟨h₁, h₂, h₃⟩ := rank_two_upperloss hn ht ht' hu
  obtain ⟨hl₁, hl₂, he⟩ := rank_two_lowerloss hn hl
  have hp : 0 < n := by linarith
  have hlt := (div_lt_iff₀ hp).mp ((h₁.trans h₂).trans_lt h₃)
  rw [he] at hl₂
  have hs : 0 ≤ (n - 8) ^ 2 / (128 * n) := by positivity
  linarith only [hl₁, hl₂, hlt, hs]

end PositiveSquareEnergy
