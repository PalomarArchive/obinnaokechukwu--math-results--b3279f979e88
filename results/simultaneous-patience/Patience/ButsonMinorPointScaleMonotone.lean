module
public import Patience.ButsonMinorPointAPAnchor
public import Patience.ButsonMinorPointScalingModel

/-! # Actual Ψ comparison: verified exponent and very-small boundary

de la Bretèche–Tenenbaum §5.2 first extends the ratio estimate below
y by the ordinary integer count. For the local Harper anchor Y≤N,
the actual saddle antitonicity then permits α(N,y) in place of
α(Y,y) as long as the count argument is no larger than Y. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The true coefficient Ψ(t,y) counts every positive integer up
to t when 0≤t≤y, with the exact integer rounding. -/
theorem minorTrueSmoothCount_eq_floor_below {t y : ℝ} (hty : t≤y) :
    (friables ⌊t⌋₊ y).card = ⌊t⌋₊ := by
  have he : friables ⌊t⌋₊ y = Icc 1 ⌊t⌋₊ := by
    ext n
    rw [mem_friables_iff,Finset.mem_Icc]
    constructor
    · rintro ⟨hu,hp,_⟩
      exact ⟨hp,hu⟩
    · rintro ⟨hn1,hn⟩
      have hn0 : 0<n := by omega
      refine ⟨hn,hn0,fun p _ hd => ?_⟩
      have hpn : (p:ℝ)≤(n:ℝ) := by exact_mod_cast Nat.le_of_dvd hn0 hd
      exact hpn.trans (((Nat.le_floor_iff' hn0.ne').1 hn).trans hty)
  rw [he]
  simp [Nat.card_Icc]

/-- The actual local-anchor count comparison permits the smaller
original saddle exponent, not a model-based approximation. -/
theorem minorTrueSmoothCount_scale_weaken_exponent {t Y N y A : ℝ}
    (ht : 0<t) (htY : t≤Y) (hY : 1<Y) (hYN : Y≤N) (hy : 2≤y) (hA : 0≤A)
    (hscale : ((friables ⌊t⌋₊ y).card:ℝ) ≤
      A*((friables ⌊Y⌋₊ y).card:ℝ)*(t/Y)^(smoothSaddle Y y)) :
    ((friables ⌊t⌋₊ y).card:ℝ) ≤
      A*((friables ⌊Y⌋₊ y).card:ℝ)*(t/Y)^(smoothSaddle N y) := by
  have hY0 := zero_lt_one.trans hY
  have hα := smoothSaddle_antitone_first hY hYN hy
  refine hscale.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact rpow_le_rpow_of_exponent_ge (div_pos ht hY0) ((div_le_one hY0).2 htY) hα

/-- The below-y part of the source ratio bound follows from its
boundary estimate at y, at a fixed numerical loss ≤2 from floors. -/
theorem minorTrueSmoothCount_scale_below_y {t Y y α A : ℝ}
    (ht : 0<t) (hty : t≤y) (hy : 2≤y) (hyY : y≤Y) (ha : α≤1) (_hA : 0≤A)
    (hbound : ((friables ⌊y⌋₊ y).card:ℝ) ≤
      A*((friables ⌊Y⌋₊ y).card:ℝ)*(y/Y)^α) :
    ((friables ⌊t⌋₊ y).card:ℝ) ≤
      (2*A)*((friables ⌊Y⌋₊ y).card:ℝ)*(t/Y)^α := by
  have hy0 : 0<y := by linarith
  have hY0 := hy0.trans_le hyY
  have hfy : y≤2*(⌊y⌋₊:ℝ) := by
    have h1 : (1:ℝ)≤(⌊y⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_floor (n:=1) (by simpa only [Nat.cast_one] using
        (show (1:ℝ)≤y by linarith)))
    linarith only [Nat.lt_floor_add_one y,h1]
  have hf : (⌊t⌋₊:ℝ)≤t := Nat.floor_le ht.le
  rw [minorTrueSmoothCount_eq_floor_below hty]
  rw [minorTrueSmoothCount_eq_floor_below (le_rfl : y≤y)] at hbound
  have hα : t/y≤(t/y)^α := by
    exact (rpow_one (t/y)).symm.trans_le <|
      rpow_le_rpow_of_exponent_ge (div_pos ht hy0) ((div_le_one hy0).2 hty) ha
  have he : (t/y)^α*(y/Y)^α=(t/Y)^α := by
    rw [← mul_rpow (div_nonneg ht.le hy0.le) (div_nonneg hy0.le hY0.le)]
    congr 1
    field_simp
  calc
    _ ≤ t := hf
    _ = (t/y)*y := by field_simp
    _ ≤ (t/y)^α*y := mul_le_mul_of_nonneg_right hα hy0.le
    _ ≤ (t/y)^α*(2*(⌊y⌋₊:ℝ)) := by gcongr
    _ ≤ (t/y)^α*(2*(A*((friables ⌊Y⌋₊ y).card:ℝ)*(y/Y)^α)) := by gcongr
    _ = _ := by
      calc
        _ = (2*A)*((friables ⌊Y⌋₊ y).card:ℝ)*((t/y)^α*(y/Y)^α) := by ring
        _ = _ := by rw [he]

end
end Patience.Sharp
