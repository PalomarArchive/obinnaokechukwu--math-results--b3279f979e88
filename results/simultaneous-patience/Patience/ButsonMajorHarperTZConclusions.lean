module
public import Patience.ButsonMajorHarperSharpConclusions
public import Patience.ButsonMinorMomentTZDensityAdapter

/-! # The literal Thorner–Zaman source input and the sharp conclusions -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology

/-- The closed-cutoff source adapter extends to (1le Y<4) by
including the same zeros at height (4Y). The absolute constant
absorbs (4^{127}); the actual log-free exponent stays 127. -/
theorem smoothHarper_primitive_density_of_tz (hTZ : sourceTZPrimitiveDensity127) :
    smoothHarperPrimitiveLogFreeDensity ((1088*(10:ℝ)^421)*(4:ℝ)^127) 127 := by
  intro q _ χ hPrim hχ Y σ hY hσ S hS
  have hQ : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQY : (0:ℝ)≤(q:ℝ)*Y := by positivity
  have hK : 0≤1088*(10:ℝ)^421 := by positivity
  have hCount := source_tz_single_character_density127_of_primitive hTZ q χ hχ (4*Y) σ
    (by linarith) hσ.1 hσ.2 S (fun ρ hρ => by
      obtain ⟨hβ,hρY,hρZ⟩ := hS ρ hρ
      exact ⟨hρZ,hβ,hρY.trans (by linarith)⟩)
  have hExp : 127*(1-σ)≤(127:ℝ) := by linarith [hσ.1]
  have hC := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤4 by norm_num) hExp
  calc
    _ ≤ (1088*(10:ℝ)^421)*((q:ℝ)*(4*Y))^(127*(1-σ)) := by
      rw [show χ.conductor=q from hPrim] at hCount
      exact hCount
    _ = (1088*(10:ℝ)^421)*((4:ℝ)^(127*(1-σ))*((q:ℝ)*Y)^(127*(1-σ))) := by
      rw [show (q:ℝ)*(4*Y)=4*((q:ℝ)*Y) by ring, mul_rpow (by norm_num) hQY]
    _ ≤ (1088*(10:ℝ)^421)*((4:ℝ)^127*((q:ℝ)*Y)^(127*(1-σ))) := by
      have hC' : (4:ℝ)^(127*(1-σ))≤(4:ℝ)^(127:ℕ) :=
        hC.trans_eq (by norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC'
        (Real.rpow_nonneg hQY _)) hK
    _ = _ := (mul_assoc (1088*(10:ℝ)^421) ((4:ℝ)^127) _).symm

/-- The actual common contour follows from the literal TZ source and
real gap, for eventually all exponents above the explicit threshold. -/
theorem smoothHarper_cutoff2001_contour_of_tz_and_gap {g : ℝ}
    (hg : 0<g) (hTZ : sourceTZPrimitiveDensity127) (hGap : SmoothHarperPrimitiveRealGap g) :
    ∀ᶠ κ : ℕ in atTop, 4575556000≤κ ∧
      ∃ C : ℝ, 0<C ∧ SmoothMomentNonprincipalContour κ C := by
  have h := smoothHarper_cutoff2001_contour_of_density_and_gap (by positivity)
    (by norm_num : (0:ℝ)<127) hg (smoothHarper_primitive_density_of_tz hTZ) hGap
  filter_upwards [h] with κ hk
  have hh := hk.2.1
  norm_num at hh
  refine ⟨?_,hk.2.2⟩
  exact_mod_cast hh

/-- The two analytic conclusions and all seven sharp rates from the
literal source density input and the genuine primitive gap. -/
theorem smoothHarper_sharp_conclusions_of_tz_and_gap {g : ℝ}
    (hg : 0<g) (hTZ : sourceTZPrimitiveDensity127) (hGap : SmoothHarperPrimitiveRealGap g) :
    ∀ C : ℝ, 0<C → SmoothHarperSharpConclusions C :=
  smoothHarper_sharp_conclusions_of_density_and_gap (by positivity)
    (by norm_num : (0:ℝ)<127) hg (smoothHarper_primitive_density_of_tz hTZ) hGap

end Patience.Sharp
