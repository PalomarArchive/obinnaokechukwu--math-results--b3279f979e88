module
public import Patience.ButsonMinorPointAPPrefix

/-! # Lower edge of Harper's centered close-pair progressions

A centered AP around a small fixed member cannot be fed into
Smooth Numbers Result 3 with an interval of length 2V. When its
lower endpoint is too small, use instead the actual short prefix
through min(Y, floor(4V)); otherwise the source's length condition
holds exactly. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The genuinely short centered progression at the lower edge is
included in a prefix with both exact finite cutoffs retained. -/
theorem minorCloseAP_subset_lower_prefix (Y m r : ℕ) {y V : ℝ}
    (hm : (m:ℝ)<3*V) :
    minorSmoothProgression Y y ((m:ℝ)-V) (2*V) (m%r) r ⊆
      minorSmoothProgression (min Y ⌊4*V⌋₊) y 0 (min Y ⌊4*V⌋₊:ℕ) (m%r) r := by
  intro n hn
  obtain ⟨hS,_,hup,hr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hY,hn0,hp⟩ := mem_friables_iff.mp hS
  have hV : (n:ℝ)≤4*V := by linarith
  have hnC : n≤min Y ⌊4*V⌋₊ := le_min hY (Nat.le_floor hV)
  exact Finset.mem_filter.mpr ⟨mem_friables_iff.mpr ⟨hnC,hn0,hp⟩,by positivity,
    by simpa using (show (n:ℝ)≤(min Y ⌊4*V⌋₊:ℕ) by exact_mod_cast hnC),hr⟩

/-- Quantitative source bounds are applied only on their valid
side of the lower edge; the other side uses the proved prefix
dyadic count. -/
theorem minorCloseAP_card_le_edge_dyadic (Y m r J : ℕ) {y V : ℝ}
    (hm : (m:ℝ)<3*V) (hr : 0<r) (hy : 0<y)
    (hJ : (min Y ⌊4*V⌋₊:ℕ)<(2:ℝ)^J*((r:ℝ)*y)) :
    ((minorSmoothProgression Y y ((m:ℝ)-V) (2*V) (m%r) r).card:ℝ) ≤
      y+1 + ∑ j ∈ range J, ((minorSmoothProgression (min Y ⌊4*V⌋₊) y
        ((2:ℝ)^j*((r:ℝ)*y)) ((2:ℝ)^j*((r:ℝ)*y)) (m%r) r).card:ℝ) := by
  have hcard := Finset.card_le_card (minorCloseAP_subset_lower_prefix Y m r (y:=y) hm)
  have h := (Nat.cast_le.mpr hcard : (_:ℝ)≤_).trans
    (minorAPPrefix_card_le_dyadic (min Y ⌊4*V⌋₊) (m%r) r J hr hy hJ)
  simpa only [Nat.cast_sum] using h

/-- Away from the edge, the source length condition Z≤B follows
from m≥3V. The lower-size condition ry≤2V is separate and explicit. -/
theorem minorCloseAP_upper_eligible {m r : ℕ} {y V : ℝ}
    (hm : 3*V≤(m:ℝ)) (hs : (r:ℝ)*y≤2*V) :
    (r:ℝ)*y≤2*V ∧ 2*V≤(m:ℝ)-V := ⟨hs,by linarith⟩

/-- In the published far split, the initial distance
V=X/(2^j q L² y) is already at least r y under the exact size
condition q² L² y³≤X and dyadic bound 2^j≤y. -/
theorem minorCloseAP_source_initial_size {X L y : ℝ} {q r j : ℕ}
    (hL : 0<L) (hy : 0<y) (hq : 0<q) (hr : r≤q)
    (hdy : (2:ℝ)^j≤y) (hX : (q:ℝ)^2*L^2*y^3≤X) :
    (r:ℝ)*y ≤ X/((2:ℝ)^j*(q:ℝ)*L^2*y) := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hrq : (r:ℝ)≤q := by exact_mod_cast hr
  refine (le_div_iff₀ (by positivity)).2 ?_
  calc
    _ ≤ ((q:ℝ)*y)*((2:ℝ)^j*(q:ℝ)*L^2*y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrq hy.le) (by positivity)
    _ = (2:ℝ)^j*((q:ℝ)^2*L^2*y^2) := by ring
    _ ≤ y*((q:ℝ)^2*L^2*y^2) := mul_le_mul_of_nonneg_right hdy (by positivity)
    _ = (q:ℝ)^2*L^2*y^3 := by ring
    _ ≤ X := hX

/-- Thus every annulus scale from the published initial distance
meets the progression's minimum length condition, independently
of the lower-edge handling. -/
theorem minorCloseAP_source_dyadic_size {X L y : ℝ} {q r j k : ℕ}
    (hL : 0<L) (hy : 0<y) (hq : 0<q) (hr : r≤q)
    (hdy : (2:ℝ)^j≤y) (hX : (q:ℝ)^2*L^2*y^3≤X) :
    (r:ℝ)*y ≤ 2*((2:ℝ)^k*(X/((2:ℝ)^j*(q:ℝ)*L^2*y))) := by
  have hi := minorCloseAP_source_initial_size hL hy hq hr hdy hX
  have hv : 0≤X/((2:ℝ)^j*(q:ℝ)*L^2*y) := (by positivity : (0:ℝ)≤(r:ℝ)*y).trans hi
  have h₁ : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  exact hi.trans (by nlinarith only [hv,mul_le_mul_of_nonneg_right h₁ hv])

/-- Literal shell indices in Harper's source satisfy 2^j≤y; the
extra covering power is not erroneously used as a shell index. -/
theorem minorHarper_source_shell_pow_le {y : ℝ} (hy : 1≤y) {j : ℕ}
    (hj : j∈range (⌊Real.log y/Real.log 2⌋₊+1)) : (2:ℝ)^j≤y := by
  have hy0 := zero_lt_one.trans_le hy
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog0 : 0≤Real.log y := Real.log_nonneg hy
  have hfloor := Nat.floor_le (div_nonneg hlog0 hlog2.le)
  have hj' : (j:ℝ)≤(⌊Real.log y/Real.log 2⌋₊:ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  apply (Real.log_le_log_iff (by positivity : (0:ℝ)<2^j) hy0).1
  rw [Real.log_pow]
  exact (le_div_iff₀ hlog2).1 (hj'.trans hfloor)

end
end Patience.Sharp
