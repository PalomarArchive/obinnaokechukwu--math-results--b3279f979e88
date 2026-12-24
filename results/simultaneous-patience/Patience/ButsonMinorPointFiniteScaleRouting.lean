module
public import Patience.ButsonMinorPointLocalFibers
public import Patience.ButsonMinorPointLocalRatioHT
public import Patience.ButsonMinorPointSourceScale

/-! # Harper finite progression scales from one actual local ratio

Every queried dyadic endpoint lies within a fixed factor of the
true local right anchor. A single ratio bound on this window
therefore discharges the separate finite premise lists.
The ratio itself concerns actual smooth counts. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Actual source-shaped ratio assertion, indexed by its endpoint
range and true local smooth count. -/
def minorTrueRatioAt (Y : ℕ) (y α A G : ℝ) : Prop :=
  ∀ t : ℝ, 0<t → t≤G*(Y:ℝ) →
    ((friables ⌊t⌋₊ y).card:ℝ) ≤
      A*((friables Y y).card:ℝ)*(t/(Y:ℝ))^α

/-- Each endpoint of one AP is bounded by 2yT. -/
theorem minorAPCountScaleAt_of_ratio {Y : ℕ} {y α A G T : ℝ}
    (hy : 1≤y) (hT : 0<T) (hmax : 2*y*T≤G*(Y:ℝ))
    (hR : minorTrueRatioAt Y y α A G) : minorAPCountScaleAt Y y α A T := by
  intro j hj
  have hpow := minorHarper_source_shell_pow_le hy hj
  have he : (2:ℝ)^(j+1)*T≤2*y*T := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hT.le
  exact hR _ (by positivity) (he.trans hmax)

/-- Every queried band of the prefix ending at Z≤Y stays within
twice the original right anchor, including its last overshoot. -/
theorem minorAPPrefixScales_of_ratio_at {Y Z r J : ℕ} {y α A G : ℝ}
    (hy : 1≤y) (hr : 0<r) (hZ : Z≤Y) (hG : 2≤G)
    (hlast : J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Z:ℝ))
    (hR : minorTrueRatioAt Y y α A G) : minorAPPrefixScales Y J y α A := by
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hy0 := zero_lt_one.trans_le hy
  obtain hJ | hJ := hlast
  · omega
  · apply minorAPCountScaleAt_of_ratio hy (by positivity) _ hR
    have hh : (2:ℝ)^(i+1)≤(2:ℝ)^J := pow_le_pow_right₀ (by norm_num) (by omega)
    have hZ' : (Z:ℝ)≤Y := by exact_mod_cast hZ
    calc
      _ ≤ (2:ℝ)^(i+1)*((r:ℝ)*y) := by
        rw [pow_succ']
        nlinarith only [mul_le_mul_of_nonneg_right hr1 (show 0≤(2:ℝ)*2^i*y by positivity)]
      _ ≤ (2:ℝ)^J*((r:ℝ)*y) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ 2*(Z:ℝ) := hJ
      _ ≤ G*(Y:ℝ) := mul_le_mul hG hZ' (by positivity) (by positivity)

/-- For the actual far distance cover, each cumulative V remains
at most four times the true rounded cutoff Y, not four times X.
That factor is enough to certify every centered AP endpoint. -/
theorem minorHarper_far_radius_le_four_cutoff {X U L : ℝ} {k : ℕ}
    (hX : 0<X) (hU : 0<U) (hL : 1≤L) (hY : 1≤X/U)
    (hk : k∈range (⌊log L/log 2⌋₊+1)) :
    (2:ℝ)^(k+1)*(X/(U*L)) ≤ 4*(⌊X/U⌋₊:ℝ) := by
  have hL0 := zero_lt_one.trans_le hL
  have hpow := minorHarper_source_shell_pow_le hL hk
  have h₁ := Nat.lt_floor_add_one (X/U)
  have h₂ : (1:ℝ)≤(⌊X/U⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (n:=1) (by simpa only [Nat.cast_one] using hY))
  have hR := mul_le_mul_of_nonneg_right hpow (show 0≤2*(X/(U*L)) by positivity)
  have he : L*(2*(X/(U*L)))=2*(X/U) := by field_simp
  rw [he] at hR
  rw [pow_succ']
  nlinarith only [h₁,h₂,hR]

/-- With V≤4Y, all direct centered AP endpoints lie below 16Y.
The lower edge prefix counts can be handled by the preceding 2Y
bound despite negative/short lower endpoints. -/
theorem minorAPCountScaleAt_center_of_ratio {Y r : ℕ} {y α A V G : ℝ}
    (hy : 1≤y) (hr : 0<r) (hV : 0<V) (hVY : V≤4*(Y:ℝ)) (hG : 16≤G)
    (hR : minorTrueRatioAt Y y α A G) :
    minorAPCountScaleAt Y y α A ((2*V)/((r:ℝ)*y)) := by
  have hy0 := zero_lt_one.trans_le hy
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  apply minorAPCountScaleAt_of_ratio hy (by positivity) _ hR
  have he : 2*y*(2*V/((r:ℝ)*y))=4*V/(r:ℝ) := by field_simp; ring
  rw [he]
  apply (div_le_iff₀ hr0).2
  have hh := mul_le_mul_of_nonneg_right hVY (by norm_num : (0:ℝ)≤4)
  have h := mul_le_mul hG hr1 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤G)
  nlinarith only [hh,mul_le_mul_of_nonneg_right h (by positivity : 0≤(Y:ℝ))]

end
end Patience.Sharp
