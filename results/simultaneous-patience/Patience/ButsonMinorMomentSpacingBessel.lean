module
public import Patience.ButsonMinorMomentSpacingWindow
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Geometric large-sieve energy bound from disjoint circle windows
and Parseval, for the genuinely separated phases. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory
noncomputable section

private theorem momentWindow_ball (N : ℕ) (x a : UnitAddCircle) :
    momentSpacingWindow N (x-a) =
      if ‖x-a‖ ≤ 1/(6*(N:ℝ)) then 1 else 0 := by
  simp only [momentSpacingWindow, Set.indicator, Metric.mem_closedBall,dist_eq_norm,sub_zero]

private theorem momentWindowWave_normSq_eq_sum {N : ℕ} (hN : 0<N)
    {T : Finset UnitAddCircle}
    (hsep : ∀ ⦃a b : UnitAddCircle⦄, a∈T → b∈T → a≠b → 1/(N:ℝ)≤‖a-b‖)
    (x : UnitAddCircle) :
    ‖momentSpacingWindowWave N T x‖^2 =
      ∑ a∈T, ‖momentSpacingWindow N (x-a)‖^2 := by
  classical
  let r := 1/(6*(N:ℝ))
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  have hc : r+r<1/(N:ℝ) := by
    dsimp [r]
    have he : (1:ℝ)/(6*(N:ℝ)) = (1/6)*(1/(N:ℝ)) := by ring
    rw [he]
    nlinarith [one_div_pos.mpr hNp]
  have hex {a b : UnitAddCircle} (ha : a∈T) (hb : b∈T) (hne : a≠b)
      (hxa : ‖x-a‖≤r) : ¬ ‖x-b‖≤r := by
    intro hxb
    have he : a-b=(a-x)+(x-b) := by abel
    have hnorm : ‖a-x‖=‖x-a‖ := by rw [norm_sub_rev]
    have htri : ‖a-b‖≤r+r := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (hnorm.symm ▸ hxa) hxb)
    exact (not_lt_of_ge ((hsep ha hb hne).trans htri)) hc
  rw [momentSpacingWindowWave,Finset.sum_apply]
  by_cases h : ∃ a∈T, ‖x-a‖≤r
  · obtain ⟨a,ha,hxa⟩ := h
    have hzero (b : UnitAddCircle) (hb : b∈T) (hne : b≠a) :
        momentSpacingWindow N (x-b)=0 := by
      exact (momentWindow_ball N x b).trans (ite_eq_right (hex ha hb hne.symm hxa))
    rw [Finset.sum_eq_single_of_mem a ha hzero,
      Finset.sum_eq_single_of_mem a ha (fun b hb hne => by simp [hzero b hb hne])]
  · have hzero (b : UnitAddCircle) (hb : b∈T) : momentSpacingWindow N (x-b)=0 := by
      exact (momentWindow_ball N x b).trans (ite_eq_right (fun hxb => h ⟨b,hb,hxb⟩))
    rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero (fun b hb => by simp [hzero b hb])]
    simp

private theorem momentWindow_normSq_integral {N : ℕ} (hN : 0<N) (a : UnitAddCircle) :
    (∫ x : UnitAddCircle, ‖momentSpacingWindow N (x-a)‖^2 ∂AddCircle.haarAddCircle)
      = 1/(3*(N:ℝ)) := by
  rw [integral_sub_right_eq_self (f := fun x : UnitAddCircle => ‖momentSpacingWindow N x‖^2)]
  have he (x : UnitAddCircle) :
      ‖momentSpacingWindow N x‖^2 =
        (Metric.closedBall (0:UnitAddCircle) (1/(6*(N:ℝ)))).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x∈Metric.closedBall (0:UnitAddCircle) (1/(6*(N:ℝ)))
    · simp only [momentSpacingWindow,indicator_of_mem h,norm_one,one_pow]
    · simp only [momentSpacingWindow,indicator_of_notMem h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  simp_rw [he]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
    momentSpacingCentral_mass hN,smul_eq_mul,mul_one]

/-- Large-sieve energy of a finite set of circular phases separated
by at least 1/N, over the actual initial N frequencies. -/
theorem momentPhaseFourier_energy_le {N : ℕ} (hN : 0<N)
    {T : Finset UnitAddCircle}
    (hsep : ∀ ⦃a b : UnitAddCircle⦄, a∈T → b∈T → a≠b → 1/(N:ℝ)≤‖a-b‖) :
    (∑ n∈range N, ‖momentPhaseFourier T (-(n:ℤ))‖^2) ≤ 12*(N:ℝ)*T.card := by
  classical
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let F := momentSpacingWindowWave N T
  let r := 1/(6*(N:ℝ))
  have hr : 0<r := by positivity
  have hMem0 : MemLp (momentSpacingWindow N) 2 μ :=
    memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet 1
      (.inr (measure_ne_top _ _))
  have hMem : MemLp F 2 μ := by
    have hh := memLp_finsetSum T (fun a _ => hMem0.comp_measurePreserving (measurePreserving_sub_right μ a))
    convert hh using 1
    funext x
    rw [show F=momentSpacingWindowWave N T from rfl, momentSpacingWindowWave,Finset.sum_apply]
    rfl
  let f := hMem.toLp F
  have ht := AddCircle.hasSum_sq_fourierCoeff f
  have hcon : AddCircle.fourierCoeff f = AddCircle.fourierCoeff F :=
    AddCircle.fourierCoeff_congr_ae hMem.coeFn_toLp
  rw [hcon] at ht
  have hmass : (∫ x : UnitAddCircle, ‖f x‖^2 ∂μ) = (T.card:ℝ)/(3*(N:ℝ)) := by
    have hfun : (fun x : UnitAddCircle => ‖f x‖^2) =ᵐ[μ] fun x => ‖F x‖^2 := by
      filter_upwards [hMem.coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae hfun]
    simp_rw [F,momentWindowWave_normSq_eq_sum hN hsep]
    rw [integral_finsetSum T (f := fun a x => ‖momentSpacingWindow N (x-a)‖^2)]
    · simp only [μ,momentWindow_normSq_integral hN,Finset.sum_const,nsmul_eq_mul]
      ring
    · intro a _
      have hh := (hMem0.comp_measurePreserving (measurePreserving_sub_right μ a)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      simpa [Function.comp_def,Real.rpow_two] using hh
  have hts : (∑ n∈range N, ‖AddCircle.fourierCoeff F (n:ℤ)‖^2) ≤
      (T.card:ℝ)/(3*(N:ℝ)) := by
    let e : ℕ ↪ ℤ := ⟨fun n => n,fun _ _ h => Int.ofNat.inj h⟩
    have hs := ht.summable.sum_le_tsum ((range N).map e) (fun n _ => sq_nonneg
      ‖AddCircle.fourierCoeff F n‖)
    rw [ht.tsum_eq,hmass,Finset.sum_map] at hs
    exact hs
  have hcomp : (∑ n∈range N, ‖momentPhaseFourier T (-(n:ℤ))‖^2)*r^2 ≤
      (T.card:ℝ)/(3*(N:ℝ)) := by
    refine le_trans ?_ hts
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [show F=momentSpacingWindowWave N T from rfl,momentSpacingWindowWave_fourier,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
      (momentSpacingWindow_fourier_norm_lower hN (mem_range.mp hn)) 2) (sq_nonneg _)
  apply (le_div_iff₀ (pow_pos hr 2)).2 at hcomp
  calc
    _ ≤ _ := hcomp
    _ = _ := by
      dsimp [r]
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
      ring

end
end Patience.Sharp
