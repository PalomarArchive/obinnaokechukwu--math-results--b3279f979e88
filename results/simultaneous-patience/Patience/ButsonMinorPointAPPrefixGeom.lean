module
public import Patience.ButsonMinorPointAPApplication
public import Patience.ButsonMinorPointAPScalar

/-! # Harper §3 upper dyadic geometric factor for prefixes

At an exponent bounded below by 1/2, the weighted prefix sums are
controlled by their last interval. The exact source cover takes no
dyadic intervals when Y<ry and otherwise a single final crossing. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- Positive prefix endpoint and base supply a source-shaped finite
cover, with a lower bound on the last genuine left endpoint. -/
theorem minorAPPrefix_exists_cover {Y T : ℝ} (hT : 0<T) :
    ∃ J : ℕ, Y<(2:ℝ)^J*T ∧ (J=0 ∨ (2:ℝ)^J*T≤2*Y) := by
  by_cases hY : Y<T
  · exact ⟨0,by simpa using hY,Or.inl rfl⟩
  · have hh : 1≤Y/T := by
      exact (le_div_iff₀ hT).2 (by simpa using le_of_not_gt hY)
    obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ)<2)
    refine ⟨j+1,(div_lt_iff₀ hT).1 hhi,Or.inr ?_⟩
    have hp := mul_le_mul_of_nonneg_left ((le_div_iff₀ hT).1 hlo) (by norm_num : (0:ℝ)≤2)
    rw [pow_succ']
    nlinarith only [hp]

/-- The actual weighted sum of source AP upper bounds grows
geometrically; the factor is uniform for α∈[1/2,1]. -/
theorem minorAPPrefix_dyadic_weight_le {Y T α : ℝ} {J : ℕ}
    (hY : 0≤Y) (hT : 0<T) (ha : (1:ℝ)/2≤α) (ha1 : α≤1)
    (hJ : J=0 ∨ (2:ℝ)^J*T≤2*Y) :
    (∑ j ∈ range J, ((2:ℝ)^j*T)^α) ≤
      (2/((2:ℝ)^((1:ℝ)/2)-1))*Y^α := by
  let r := (2:ℝ)^α
  let c := (2:ℝ)^((1:ℝ)/2)-1
  have hc : 0<c := sub_pos.mpr (one_lt_rpow (by norm_num) (by norm_num))
  have ha0 : 0<α := (by norm_num : (0:ℝ)<1/2).trans_le ha
  have hr : 1<r := one_lt_rpow (by norm_num) ha0
  have hcr : c≤r-1 := sub_le_sub_right
    (rpow_le_rpow_of_exponent_le (by norm_num) ha) 1
  have hr2 : r≤2 := (rpow_le_rpow_of_exponent_le (by norm_num) ha1).trans_eq (rpow_one _)
  have hcomm (j : ℕ) : ((2:ℝ)^j)^α=r^j := by
    dsimp [r]
    rw [← rpow_natCast (2:ℝ) j,← rpow_natCast ((2:ℝ)^α) j,
      ← rpow_mul (by norm_num : (0:ℝ)≤2),← rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
  rcases hJ with rfl | hJ
  · simp only [range_zero,sum_empty]
    positivity
  have hg (J : ℕ) : (∑ j ∈ range J, r^j) ≤ r^J/(r-1) := by
    have he : (∑ j ∈ range J, r^j) = (r^J-1)/(r-1) := by
      apply (eq_div_iff (sub_pos.mpr hr).ne').2
      exact geom_sum_mul r J
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) (sub_nonneg.mpr hr.le)
  calc
    _ = (∑ j ∈ range J, r^j)*T^α := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_rpow (by positivity) hT.le,hcomm]
    _ ≤ (r^J/(r-1))*T^α :=
      mul_le_mul_of_nonneg_right (hg J) (by positivity)
    _ = (((2:ℝ)^J*T)^α)/(r-1) := by
      rw [mul_rpow (by positivity) hT.le,hcomm,div_mul_eq_mul_div]
    _ ≤ (2*Y)^α/c := by
      exact div_le_div₀ (by positivity) (rpow_le_rpow (by positivity) hJ ha0.le) hc hcr
    _ ≤ _ := by
      rw [mul_rpow (by norm_num) hY]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 (by positivity)) hc.le).trans_eq
        (by dsimp [c]; ring)

/-- Conditional prefix form of Harper Proposition 1's inner count:
initial y+1 slots and a single power of the actual right cutoff,
with explicit finite Ψ-scale hypotheses. -/
theorem minorAPPrefix_polylog_of_scales_geom {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y a q J : ℕ) (A : ℝ), 0<q → 0≤A →
        (Y:ℝ)<(2:ℝ)^J*((q:ℝ)*y) →
        (J=0 ∨ (2:ℝ)^J*((q:ℝ)*y)≤2*(Y:ℝ)) →
        minorAPPrefixScales N J y α A →
        ((minorSmoothProgression Y y 0 Y a q).card:ℝ) ≤
          y+1 + (C*A)*((friables N y).card:ℝ)*((Y:ℝ)/((q:ℝ)*(N:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_of_scales (by omega : 2≤κ)
  let c := 2/((2:ℝ)^((1:ℝ)/2)-1)
  have hc : 0<c := div_pos (by norm_num) (sub_pos.mpr (one_lt_rpow (by norm_num) (by norm_num)))
  refine ⟨D*c,mul_pos hD hc,?_⟩
  have hk : 0<κ := by omega
  have hk3 : (3:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have ha : (1:ℝ)/2<1-1/(κ:ℝ) := by
    have hh := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1:ℝ)/2*κ by linarith)
    linarith
  have hb : 1-1/(κ:ℝ)<1-1/(2*(κ:ℝ)) := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) hk0).2
      (show (κ:ℝ)<2*κ by linarith)
    linarith
  have hb0 : 0<1-1/(2*(κ:ℝ)) := by linarith
  have hb1 : 1-1/(2*(κ:ℝ))<1 := by
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<2*(κ:ℝ))]
  filter_upwards [hpref,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_lower_test hk (by norm_num : (0:ℝ)<1/2) ha,
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb] with N hpref hy hN hlo hup
  dsimp only at hpref ⊢
  intro Y a q J A hq hA hY hlast hs
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let T := y/(N:ℝ)
  let W := (Y:ℝ)/((q:ℝ)*(N:ℝ))
  have hy0 : 0<y := by linarith [hy.1]
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hT : 0<T := by dsimp [T]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  have hlast' : J=0 ∨ (2:ℝ)^J*T≤2*W := by
    refine hlast.imp_right ?_
    intro hh
    have hd := div_le_div_of_nonneg_right hh (mul_pos hq0 hN0).le
    have he : (2:ℝ)^J*((q:ℝ)*y)/((q:ℝ)*(N:ℝ))=(2:ℝ)^J*T := by dsimp [T]; field_simp
    have he' : 2*(Y:ℝ)/((q:ℝ)*(N:ℝ))=2*W := by dsimp [W]; ring
    rwa [he,he'] at hd
  have hg := minorAPPrefix_dyadic_weight_le hW hT hlo (hup.trans hb1.le) hlast'
  have h := hpref Y a q J A hq hA hY hs
  refine h.trans ?_
  apply add_le_add_right
  change (∑ j ∈ range J, D*A*((friables N y).card:ℝ)*(((2:ℝ)^j*y)/(N:ℝ))^α*log (N:ℝ)) ≤ _
  have he (j : ℕ) : ((2:ℝ)^j*y)/(N:ℝ)=(2:ℝ)^j*T := by dsimp [T]; ring
  simp only [he,← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
    (log_nonneg hN1.le)).trans_eq (by ring)

end
end Patience.Sharp
