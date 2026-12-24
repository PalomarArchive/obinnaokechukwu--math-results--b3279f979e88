module
public import Patience.ButsonMinorPointAPHarmonic
public import Patience.ButsonAnalyticSaddleRange
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Final scalar factor of Harper's short-progression harmonic estimate

At the fixed polylog cutoff, an eventual fixed exponent bound strictly
below one makes the dyadic series uniformly geometric. The exact saddle
equation and the checked Chebyshev lower bound replace the general
asymptotic for α in the published argument's last scalar step.
This does not prove any comparison of actual smooth counts. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Closed geometric majorant for the actual finite dyadic weights. -/
theorem minorAPGeom_le {a b : ℝ} (hab : a≤b) (hb : b<1) (J : ℕ) :
    (∑ j ∈ range J, ((2:ℝ)^j)^(a-1)) ≤ (1-(2:ℝ)^(b-1))⁻¹ := by
  let r : ℝ := (2:ℝ)^(b-1)
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hb)
  calc
    _ ≤ ∑ j ∈ range J, r^j := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [r]
      have he : ((2:ℝ)^j)^(b-1)=((2:ℝ)^(b-1))^j := by
        rw [← rpow_natCast (2:ℝ) j, ← rpow_natCast ((2:ℝ)^(b-1)) j,
          ← rpow_mul (by norm_num : (0:ℝ)≤2), ← rpow_mul (by norm_num : (0:ℝ)≤2)]
        congr 1
        ring
      rw [← he]
      exact rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (sub_le_sub_right hab _)
    _ ≤ _ := by
      change (∑ j ∈ range J, r^j) ≤ (1-r)⁻¹
      simpa only [← Finset.range_eq_Ico, pow_zero, one_div] using
        (geom_sum_Ico_le_of_lt_one (m:=0) (n:=J) hr.le hr1)

/-- The checked exact saddle equation bounds y^(1−α) at the
fixed polylog cutoff by an explicit multiple of log X. -/
theorem minorAPSaddle_power_le {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      (log 2/2)*y^(1-smoothSaddle N y)≤log (N:ℝ) := by
  have hκ0 : (0:ℝ)<κ := by exact_mod_cast hκ
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hyT : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hκ0).comp hl
  filter_upwards [hyT.eventually saddleTheta_lower_eventually,
    saddleCutoff_admissible hκ,eventually_ge_atTop (2:ℕ)] with N hθ hy hN
  let y := saddleCutoff κ N
  let a := smoothSaddle N y
  have hy0 : (0:ℝ)<y := by linarith [hy.1]
  have h1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  obtain ⟨ha,he⟩ := smoothSaddle_spec h1 hy.1
  have h := div_le_div_of_nonneg_right hθ (rpow_nonneg hy0.le a)
  change (log 2/2)*y/y^a ≤ Chebyshev.theta y/y^a at h
  have hE : y/y^a=y^(1-a) := by
    calc
      _ = y^(1:ℝ)/y^a := by rw [rpow_one]
      _ = _ := (rpow_sub hy0 _ _).symm
  rw [mul_div_assoc,hE] at h
  exact h.trans ((saddlePrimeSum_lower_theta ha hy.1).trans_eq he)

/-- The whole finite scalar geometric loss is O(log X), uniformly
in the number of dyadic shells at the actual saddle. -/
theorem minorAPScalar_polylog {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ J : ℕ,
      let y := saddleCutoff κ N
      let a := smoothSaddle N y
      y^(1-a)*(∑ j ∈ range J, ((2:ℝ)^j)^(a-1))≤C*log (N:ℝ) := by
  have hκ2 : (2:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have hk : 0<κ := by omega
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hden : 0<(1:ℝ)/(2*(κ:ℝ)) := by positivity
  have hb : b<1 := by dsimp [b]; linarith
  have hb0 : 0<b := by
    dsimp [b]
    have hh := (div_lt_one (by positivity : 0<2*(κ:ℝ))).2
      (show (1:ℝ)<2*(κ:ℝ) by linarith)
    linarith
  have hLb : 1-1/(κ:ℝ)<b := by
    dsimp [b]
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : 0<(1:ℝ)) (by positivity)
      hk0).2 (show (κ:ℝ)<2*κ by linarith)
    linarith
  let D := (1-(2:ℝ)^(b-1))⁻¹
  have hD : 0<D := inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hb)))
  have hL : 0<log (2:ℝ)/2 := by positivity
  refine ⟨D/(log 2/2),by positivity,?_⟩
  filter_upwards [minorAPSaddle_power_le hk,smoothSaddle_eventually_upper_test hk hb0 hb hLb,
    saddleCutoff_admissible hk] with N hpow ha hy
  let y := saddleCutoff κ N
  let a := smoothSaddle N y
  intro J
  have hbnd : y^(1-a)≤log (N:ℝ)/(log 2/2) := by
    apply (le_div_iff₀ hL).2
    simpa only [mul_comm] using hpow
  calc
    _ ≤ y^(1-a)*D := mul_le_mul_of_nonneg_left (minorAPGeom_le ha hb J)
      (rpow_nonneg (by linarith [hy.1]) _)
    _ ≤ (log (N:ℝ)/(log 2/2))*D := mul_le_mul_of_nonneg_right hbnd hD.le
    _ = _ := by ring

end
end Patience.Sharp
