module
public import Patience.ButsonMajorPerronMellinWave
public import Patience.ButsonMajorPerronCosine
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Removing the actual low cutoff from the degree-one Mellin contour -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The full signed Mellin contour with the exact complex-valued
archimedean multiplier of Drappeau–Shao, Proposition 4.5. -/
def smoothPerronFullWeightedContour (x y a H δ : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ v in -H..H,
    smoothPerronEuler y (smoothPerronLine a v)*
      (weightedPower x (smoothPerronLine a v)/(smoothPerronLine a v))*
        smoothMellinWave (δ*x) (smoothPerronLine a v)

private theorem mellinTail_integrable {z : ℂ} (hz : 0<z.re) (δ l r : ℝ)
    (hl : 0≤l) (hlr : l≤r) :
    IntervalIntegrable (fun t => smoothCircleChar (δ*t)*weightedPower t (z-1)) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
  have h : Integrable (fun t : ℝ => t^(z.re-1)) (volume.restrict (Ioc l r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  apply h.mono' (by unfold smoothCircleChar weightedPower; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul,weightedPower_norm (hl.trans_lt ht.1),Complex.sub_re,Complex.one_re]
  have he : ‖smoothCircleChar (δ*t)‖=1 := by
    simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  rw [he,one_mul]

/-- Exact normalized bound on the omitted low Mellin interval. -/
theorem smoothPerronFullWeightedContour_sub_truncated {r x y a H δ : ℝ}
    (hr : 0≤r) (hrx : r≤x) (hx : 0<x) (ha : 0<a) (hH : 0≤H) :
    ‖smoothPerronFullWeightedContour x y a H δ-
      smoothPerronWeightedContour r x y a H δ‖ ≤
        H/π*friableRealZeta y a*(r^a/a) := by
  let z := smoothPerronLine a
  let e (v : ℝ) := smoothPerronEuler y (z v)
  let w (t : ℝ) (v : ℝ) := smoothCircleChar (δ*t)*weightedPower t (z v-1)
  let d := (2*(π:ℂ))⁻¹
  let F₁ (v : ℝ) := e v*(∫ t in (0:ℝ)..x,w t v)
  let F₂ (v : ℝ) := e v*(∫ t in r..x,w t v)
  let F₀ (v : ℝ) := e v*(∫ t in (0:ℝ)..r,w t v)
  have hz (v : ℝ) : (z v).re=a := by
    simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hz₀ (v : ℝ) : z v≠0 := by
    intro h
    have hf := congrArg Complex.re h
    rw [hz,Complex.zero_re] at hf
    exact ha.ne' hf
  have hcon : Continuous z := by unfold z smoothPerronLine; fun_prop
  have he : Continuous e := by
    unfold e smoothPerronEuler
    apply continuous_finsetProd
    intro p hp
    have hs : Continuous (fun v => 1-smoothPerronGeo p (z v)) := by
      unfold smoothPerronGeo
      fun_prop
    apply hs.inv₀
    intro v he
    have H := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1 (z:=z v) (by rwa [hz])
    rw [← sub_eq_zero.mp he,norm_one] at H
    exact (lt_irrefl _) H
  have hT (l r : ℝ) (hl : 0≤l) (hlr : l≤r) :
      Continuous (fun v => ∫ t in l..r,w t v) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    simp_rw [intervalIntegral.integral_of_le hlr]
    apply continuousAt_of_dominated (bound:=fun t => t^(a-1))
    · exact Filter.Eventually.of_forall (fun u => by unfold w weightedPower smoothCircleChar; fun_prop)
    · apply Filter.Eventually.of_forall
      intro u
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold w
      rw [norm_mul,show ‖smoothCircleChar (δ*t)‖=1 by
        simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re],
        one_mul,weightedPower_norm (hl.trans_lt ht.1),Complex.sub_re,hz,Complex.one_re]
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      unfold w weightedPower
      fun_prop
  have hF₁i : IntervalIntegrable F₁ volume (-H) H :=
    (he.mul (hT 0 x le_rfl hx.le)).intervalIntegrable _ _
  have hF₂i : IntervalIntegrable F₂ volume (-H) H :=
    (he.mul (hT r x hr hrx)).intervalIntegrable _ _
  have hsplit : (fun v => F₁ v-F₂ v)=F₀ := by
    funext v
    unfold F₁ F₂ F₀
    rw [← mul_sub]
    congr 1
    have H1 := mellinTail_integrable (z:=z v) (by rwa [hz]) δ 0 r le_rfl hr
    have H2 := mellinTail_integrable (z:=z v) (by rwa [hz]) δ r x hr hrx
    rw [← intervalIntegral.integral_add_adjacent_intervals H1 H2,add_sub_cancel_right]
  have h1 : smoothPerronFullWeightedContour x y a H δ=d*∫ v in -H..H,F₁ v := by
    unfold smoothPerronFullWeightedContour
    congr 1
    apply intervalIntegral.integral_congr
    intro v _
    unfold F₁
    rw [smoothMellinWave_scaled hx (hz₀ v)]
    ring
  have h2 : smoothPerronWeightedContour r x y a H δ=d*∫ v in -H..H,F₂ v := rfl
  have hm : 0≤H/π := by positivity
  have hB (v : ℝ) (_ : v∈uIoc (-H) H) : ‖F₀ v‖≤friableRealZeta y a*(r^a/a) := by
    have hCos : 0≤smoothPerronPrimeCosineMass y a v := by
      unfold smoothPerronPrimeCosineMass
      exact Finset.sum_nonneg (fun p _ => mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity))
    have hh := (smoothPerronEuler_cosine_damping ha y v).trans
      (mul_le_of_le_one_right (friableRealZeta_pos y ha).le (exp_le_one_iff.mpr (by linarith)))
    unfold F₀
    rw [norm_mul]
    apply mul_le_mul hh _ (norm_nonneg _) (friableRealZeta_pos y ha).le
    simpa only [w,hz] using smoothMellinWave_initial_interval_bound hr (z:=z v) (by rwa [hz]) δ
  rw [h1,h2,← mul_sub,← intervalIntegral.integral_sub hF₁i hF₂i,hsplit,norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hB
  have hh : |H- -H|=2*H := by rw [abs_of_nonneg (by linarith)]; ring
  rw [hh] at hI
  unfold d
  rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

end
end Patience.Sharp
