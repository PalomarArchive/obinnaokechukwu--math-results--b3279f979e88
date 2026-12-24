module
public import Patience.ButsonMinorMomentSpacingFejerLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Local smoothing of the reciprocal-distance cutoff. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory
noncomputable section

private theorem spacingBase_nonneg {X Δ : ℝ} (hX : 0≤X) (x : UnitAddCircle) :
    0≤momentSpacingBase X Δ x := by
  unfold momentSpacingBase
  split <;> positivity

/-- Enlarging the cutoff by the smoothing radius never reduces the
reciprocal-distance weight by more than a factor of two. -/
theorem momentSpacingBase_translate_le {X Δ ρ : ℝ} (hX : 0≤X) (hρ : X*ρ≤1)
    (z t : UnitAddCircle) (ht : ‖t‖≤ρ) :
    momentSpacingBase X Δ z ≤ 2*momentSpacingBase X (min (1/2) (Δ+ρ)) (z-t) := by
  by_cases hz : ‖z‖≤Δ
  · have htri := norm_sub_le z t
    have hhalf : ‖z-t‖≤(1:ℝ)/2 := by
      simpa using (AddCircle.norm_le_half_period (x:=z-t) (1:ℝ) one_ne_zero)
    have hc : ‖z-t‖≤ min (1/2) (Δ+ρ) := le_min hhalf (htri.trans (add_le_add hz ht))
    have hp : 0<1+X*‖z‖ := by positivity
    have hq : 0<1+X*‖z-t‖ := by positivity
    have hdist : X*‖z-t‖≤X*‖z‖+X*ρ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl ht)) hX
    simp only [momentSpacingBase,ite_eq_left hz,ite_eq_left hc]
    rw [inv_eq_one_div,inv_eq_one_div, mul_one_div]
    exact (div_le_div_iff₀ hp hq).2 (by nlinarith [mul_nonneg hX (norm_nonneg z)])
  · simp only [momentSpacingBase,ite_eq_right hz]
    split <;> positivity

/-- Circle Haar probability of the exact central smoothing interval. -/
theorem momentSpacingCentral_mass {N : ℕ} (hN : 0<N) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Metric.closedBall (0:UnitAddCircle) (1/(6*(N:ℝ)))) = 1/(3*(N:ℝ)) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hnp : (0:ℝ)<N := by linarith
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have hmin : min (1:ℝ) (2*(1/(6*(N:ℝ))))=2*(1/(6*(N:ℝ))) := by
    refine min_eq_right ?_
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  rw [←hvol, Measure.real, AddCircle.volume_closedBall, hmin, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  norm_num

/-- The actual Fejér smoothing majorizes the cutoff reciprocal-distance
kernel after enlarging its support, using its exact central mass. -/
theorem momentSpacingBase_smooth_le {N : ℕ} (hN : 0<N) {X Δ : ℝ}
    (hX : 0≤X) (hXN : X≤N) (z : UnitAddCircle) :
    momentSpacingBase X Δ z ≤ 24 *
      (∫ t : UnitAddCircle,
        (momentFejer N t).re * momentSpacingBase X (min (1/2) (Δ+1/(6*(N:ℝ)))) (z-t)
          ∂AddCircle.haarAddCircle) := by
  have hNc : (0:ℝ)<N := by exact_mod_cast hN
  let r : ℝ := 1/(6*(N:ℝ))
  let F := Metric.closedBall (0:UnitAddCircle) r
  let c := (N:ℝ)/8 * momentSpacingBase X Δ z
  have hr : 0≤r := by positivity
  have hXr : X*r ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hXN hr).trans ?_
    dsimp [r]
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hp (t : UnitAddCircle) :
      F.indicator (fun _ => c) t ≤
        (momentFejer N t).re * momentSpacingBase X (min (1/2) (Δ+r)) (z-t) := by
    have hbase := spacingBase_nonneg hX (Δ:=min (1/2) (Δ+r)) (z-t)
    by_cases ht : t∈F
    · rw [indicator_of_mem ht]
      have hsmall : ‖t‖≤r := by simpa [F,Metric.mem_closedBall,dist_eq_norm] using ht
      have hL := momentFejer_re_lower hN t hsmall
      have hF := momentSpacingBase_translate_le (Δ:=Δ) hX hXr z t hsmall
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hL hbase)
      dsimp [c]
      nlinarith [mul_le_mul_of_nonneg_left hF hNc.le]
    · rw [indicator_of_notMem ht, momentFejer_eq_ofReal, Complex.ofReal_re]
      positivity
  have hcD : Continuous (momentDirichlet N) := by
    unfold momentDirichlet
    exact continuous_finsetSum _ (fun _ _ => (AddCircle.fourier _).continuous)
  have hcF : Continuous (fun t => (momentFejer N t).re) := by
    have hcon : Continuous (momentFejer N) := by
      unfold momentFejer
      exact continuous_const.mul (hcD.mul hcD.star)
    exact Complex.continuous_re.comp hcon
  have hc0 : Continuous (fun t : UnitAddCircle => (1+X*‖z-t‖)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  let U := {t : UnitAddCircle | ‖z-t‖≤min (1/2) (Δ+r)}
  have hm : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  have hi0 := (hcF.mul hc0).integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun t : UnitAddCircle =>
      (momentFejer N t).re * momentSpacingBase X (min (1/2) (Δ+r)) (z-t))
        AddCircle.haarAddCircle := by
    convert hi0.indicator hm using 1
    ext t
    by_cases ht : ‖z-t‖≤min (1/2) (Δ+r)
    · have ht' : t∈U := ht
      simp only [momentSpacingBase, ite_eq_left ht, indicator_of_mem ht', Pi.mul_apply]
    · have ht' : t∉U := ht
      simp only [momentSpacingBase, ite_eq_right ht, indicator_of_notMem ht', mul_zero]
  have hI := integral_mono ((integrable_const c).indicator Metric.isClosed_closedBall.measurableSet) hi hp
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
    momentSpacingCentral_mass hN,smul_eq_mul] at hI
  have hcalc : (1 / (3 * (N:ℝ))) * c = momentSpacingBase X Δ z/24 := by
    dsimp [c]
    field_simp
    ring
  rw [hcalc] at hI
  nlinarith

end
end Patience.Sharp
