module

public import PositiveSquareEnergy.PhaseDeterminant
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A strict sector for the sum of two nonzero vectors

Center the three real lifts at the midpoint of the summand arguments.
The cosine of the relative argument stays positive. Normalization at
infinity then selects the correct half-circle throughout the ray.
-/

namespace PositiveSquareEnergy

open Filter Set Real
open Complex (I)
open scoped Topology

theorem abs_lt_pi_div_two_of_cos_pos {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 0)) (hp : ∀ t, 0 < t → 0 < cos (f t))
    {t : ℝ} (ht : 0 < t) : |f t| < π / 2 := by
  have he := hl.abs.eventually (gt_mem_nhds (by simpa using Real.pi_div_two_pos :
    |(0 : ℝ)| < π / 2))
  obtain ⟨s, hs, hs'⟩ := ((eventually_gt_atTop (0 : ℝ)).and he).exists
  by_contra! hn
  obtain ⟨x, hx, hxe⟩ := isPreconnected_Ioi.intermediate_value
    (mem_Ioi.mpr hs) (mem_Ioi.mpr ht) hc.abs (show π / 2 ∈ Icc |f s| |f t| from ⟨hs'.le, hn⟩)
  change |f x| = π / 2 at hxe
  have h := hp x hx
  rw [← Real.cos_abs, hxe, Real.cos_pi_div_two] at h
  exact lt_irrefl _ h

private theorem rotated_components {a b c r s u : ℝ}
    (h : (u : ℂ) * Complex.exp ((c : ℂ) * I) =
      (r : ℂ) * Complex.exp ((a : ℂ) * I) + (s : ℂ) * Complex.exp ((b : ℂ) * I))
    (x : ℝ) :
    u * cos (c - x) = r * cos (a - x) + s * cos (b - x) ∧
    u * sin (c - x) = r * sin (a - x) + s * sin (b - x) := by
  have hc : u * cos c = r * cos a + s * cos b := by simpa using congrArg Complex.re h
  have hs : u * sin c = r * sin a + s * sin b := by simpa using congrArg Complex.im h
  constructor
  · simp only [Real.cos_sub]
    linear_combination cos x * hc + sin x * hs
  · simp only [Real.sin_sub]
    linear_combination cos x * hs - sin x * hc

private theorem sector_endpoint {a b c s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hw : |b - a| < π) (hd : |c - a| < π) (he : u * sin (c - a) = s * sin (b - a)) :
    (a < b → a < c) ∧ (b < a → c < a) ∧ (a = b → c = a) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hw
  obtain ⟨hl', hr'⟩ := abs_lt.mp hd
  refine ⟨fun hab => ?_, fun hba => ?_, fun hab => ?_⟩
  · by_contra! h
    have hp := mul_pos hs (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hr)
    exact (mul_nonpos_of_nonneg_of_nonpos hu.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr h) hl'.le)).not_gt (he.symm ▸ hp)
  · by_contra! h
    have hn := mul_neg_of_pos_of_neg hs (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hba) hl)
    exact (mul_nonneg hu.le
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) hr'.le)).not_gt (he.symm ▸ hn)
  · rw [← hab, sub_self, sin_zero, mul_zero] at he
    rcases lt_trichotomy c a with hc | hc | hc
    · exact ((mul_neg_of_pos_of_neg hu (sin_neg_of_neg_of_neg_pi_lt
        (sub_neg.mpr hc) hl')).ne he).elim
    · exact hc
    · exact ((mul_pos hu (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hc) hr')).ne' he).elim

theorem phase_between_of_sector {α β θ : ℝ → ℝ}
    (hcα : ContinuousOn α (Ioi 0)) (hcβ : ContinuousOn β (Ioi 0))
    (hcθ : ContinuousOn θ (Ioi 0)) (hlα : Tendsto α atTop (𝓝 0))
    (hlβ : Tendsto β atTop (𝓝 0)) (hlθ : Tendsto θ atTop (𝓝 0))
    (hw : ∀ t, 0 < t → |α t - β t| < π)
    (hs : ∀ t, 0 < t → ∃ r s u : ℝ, 0 < r ∧ 0 < s ∧ 0 < u ∧
      (u : ℂ) * Complex.exp ((θ t : ℂ) * I) =
        (r : ℂ) * Complex.exp ((α t : ℂ) * I) + (s : ℂ) * Complex.exp ((β t : ℂ) * I))
    {t : ℝ} (ht : 0 < t) :
    (α t < β t → α t < θ t ∧ θ t < β t) ∧
    (β t < α t → β t < θ t ∧ θ t < α t) ∧
    (α t = β t → θ t = α t) := by
  let d (s : ℝ) := θ s - (α s + β s) / 2
  have hc : ContinuousOn d (Ioi 0) := hcθ.sub ((hcα.add hcβ).div_const 2)
  have hl : Tendsto d atTop (𝓝 0) := by
    simpa only [add_zero, zero_div, sub_zero] using hlθ.sub ((hlα.add hlβ).div_const 2)
  have hp (x : ℝ) (hx : 0 < x) : 0 < cos (d x) := by
    obtain ⟨r, s, u, hr, hs', hu, he⟩ := hs x hx
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hw x hx)
    have h₃ := (rotated_components he ((α x + β x) / 2)).1
    apply pos_of_mul_pos_right _ hu.le
    unfold d
    rw [h₃]
    exact add_pos (mul_pos hr (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
      (mul_pos hs' (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp (abs_lt_pi_div_two_of_cos_pos hc hl hp ht)
  unfold d at hd₁ hd₂
  obtain ⟨hw₁, hw₂⟩ := abs_lt.mp (hw t ht)
  have ha : |θ t - α t| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb : |θ t - β t| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨r, s, u, hr, hs', hu, he⟩ := hs t ht
  have h₁ := (rotated_components he (α t)).2
  have h₂ := (rotated_components he (β t)).2
  rw [sub_self, sin_zero, mul_zero, zero_add] at h₁
  rw [sub_self, sin_zero, mul_zero, add_zero] at h₂
  have hα := sector_endpoint hs' hu (by rw [abs_sub_comm]; exact hw t ht : |β t - α t| < π) ha h₁
  have hβ := sector_endpoint hr hu (hw t ht) hb h₂
  exact ⟨fun h => ⟨hα.1 h, hβ.2.1 h⟩, fun h => ⟨hβ.1 h, hα.2.1 h⟩, hα.2.2⟩

end PositiveSquareEnergy
