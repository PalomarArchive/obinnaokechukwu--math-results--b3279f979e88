module
public import Patience.ButsonMinorPointWavePrimeMask
public import Patience.ButsonMinorPointCloseEdge

/-! # Harper §3 true cutoff scale eligibility

The source size condition makes both the far initial distance
and the actual rounded right cutoff large enough for the
initial-slot count comparisons. It also fixes the exact discarded
small-factor scale. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The actual floored cutoff Y=floor(X/(2^j q L y)) satisfies
Y/r≥y under exactly the source hypotheses. The factor L≥2 pays
for the integer-floor loss. -/
theorem minorHarper_true_right_cutoff_ge_ry {X L y : ℝ} {q r j : ℕ}
    (hL : 2≤L) (hy : 1≤y) (hr : 0<r) (hrq : r≤q)
    (hdy : (2:ℝ)^j≤y) (hX : (q:ℝ)^2*L^2*y^3≤X) :
    y≤((⌊X/((2:ℝ)^j*(q:ℝ)*L*y)⌋₊:ℕ):ℝ)/(r:ℝ) := by
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let W := X/U
  have hq : 0<q := hr.trans_le hrq
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hqr : (r:ℝ)≤q := by exact_mod_cast hrq
  have hy0 : 0<y := zero_lt_one.trans_le hy
  have hL0 : 0<L := (by norm_num : (0:ℝ)<2).trans_le hL
  have hU : 0<U := by dsimp [U]; positivity
  have hW : (q:ℝ)*L*y≤W := by
    apply (le_div_iff₀ hU).2
    calc
      _ = (2:ℝ)^j*((q:ℝ)^2*L^2*y^2) := by dsimp [U]; ring
      _ ≤ y*((q:ℝ)^2*L^2*y^2) := mul_le_mul_of_nonneg_right hdy (by positivity)
      _ = (q:ℝ)^2*L^2*y^3 := by ring
      _ ≤ X := hX
  have hW' : 2*((r:ℝ)*y)≤W := by
    refine le_trans ?_ hW
    have hh := mul_le_mul hqr hL (by norm_num : (0:ℝ)≤2) hq0.le
    nlinarith only [mul_le_mul_of_nonneg_right hh hy0.le]
  have h₁ : 1≤(r:ℝ)*y := by
    nlinarith only [hr1,hy,mul_le_mul_of_nonneg_left hy hr0.le]
  have hbound := Nat.lt_floor_add_one W
  apply (le_div_iff₀ hr0).2
  change y*(r:ℝ)≤(⌊W⌋₊:ℝ)
  nlinarith only [hW',h₁,hbound]

/-- The original discarded summands below the source cutoff
are actual smooth terms below floor(X/(qL)); any Ψ scale bound on
that endpoint therefore immediately controls the true error. -/
theorem minorHarper_discarded_le_of_scale (X q : ℕ) {L y α A : ℝ}
    (hq : 0<q) (hL : 0<L) (hX : 0<X)
    (hscale : ((friables ⌊(X:ℝ)/((q:ℝ)*L)⌋₊ y).card:ℝ) ≤
      A*((friables X y).card:ℝ) * (((X:ℝ)/((q:ℝ)*L))/(X:ℝ))^α) :
    (((friables X y).filter (fun z : ℕ => (z:ℝ)<(X:ℝ)/((q:ℝ)*L))).card:ℝ) ≤
      A*((friables X y).card:ℝ) * (1/((q:ℝ)*L))^α := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have he : ((X:ℝ)/((q:ℝ)*L))/(X:ℝ)=1/((q:ℝ)*L) := by field_simp
  rw [← he]
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans hscale
  intro z hz
  obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,hz0,hzp⟩ := mem_friables_iff.mp hS
  exact mem_friables_iff.mpr ⟨Nat.le_floor hu.le,hz0,hzp⟩

end
end Patience.Sharp
