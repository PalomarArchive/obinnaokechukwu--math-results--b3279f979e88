module
public import Patience.ButsonMinorMomentHarperNearZero
public import Patience.ButsonMinorPointZeroPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual uniform progression-prefix counts at the source
Harper §4 local prefix floor(X/K), with a frozen global cutoff. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The near-arc progression prefix has the actual relative
Ψ(X,y)(qK)^(-α) log X bound. -/
theorem harperNear_prefix_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (a q : ℕ) (K : ℝ), 0<q → 16≤K → K≤(X:ℝ)^((1:ℝ)/100) →
        (q:ℝ)≤K*(log (X:ℝ))^12 →
        let Y := ⌊(X:ℝ)/K⌋₊
        ((minorSmoothProgression Y y 0 Y a q).card:ℝ) ≤
          C*((friables X y).card:ℝ)*((q:ℝ)*K)^(-α)*log (X:ℝ) := by
  obtain ⟨A,hA,hLocal⟩ := minorTrueRatioAt_polylog_actual (show 8≤κ by omega)
  obtain ⟨B,hB,hGlobal⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  obtain ⟨D,hD,hAP⟩ := minorAPPrefix_of_true_local_ratio (show 3≤κ by omega)
  refine ⟨D*A*B,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hXX : Tendsto (fun X : ℕ => (X:ℝ)^((49:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100)).comp ht
  have hLs := (isLittleO_log_rpow_rpow_atTop (12:ℝ)
    (by norm_num : (0:ℝ)<1/100)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hLocal,hGlobal,hAP,harperCutoff_eventually hκp,
    smoothSaddle_eventually_lower_test hκp (by norm_num) hLow,hXX.eventually_ge_atTop 2,
    ht.eventually hLs,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with
    X hLocal hGlobal hAP hy hα hXX hLs hlog hX
  dsimp only
  intro a q K hq hK hKX hqX
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let Y := ⌊(X:ℝ)/K⌋₊
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)<X := zero_lt_one.trans_le hX1
  have hK0 : 0<K := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hLog : (log (X:ℝ))^12≤(X:ℝ)^((1:ℝ)/100) := by
    change ‖(log (X:ℝ))^(12:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/100)‖ at hLs
    rw [show (12:ℝ)=((12:ℕ):ℝ) by norm_num,rpow_natCast,
      norm_of_nonneg (pow_nonneg (log_nonneg hX1) 12),
      norm_of_nonneg (rpow_nonneg hX0.le _),one_mul] at hLs
    exact hLs
  have hq2 : (q:ℝ)≤(X:ℝ)^((2:ℝ)/100) := by
    refine hqX.trans ((mul_le_mul hKX hLog (pow_nonneg (log_nonneg hX1) _) (by positivity)).trans_eq ?_)
    rw [←rpow_add hX0]; norm_num
  have hF : (Y:ℝ)≤(X:ℝ)/K := Nat.floor_le (by positivity)
  have hF' : (X:ℝ)/K<(Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hY1 : (X:ℝ)^((1:ℝ)/2)≤Y := by
    have hYY : (X:ℝ)^((99:ℝ)/100)≤(X:ℝ)/K := by
      refine (le_div_iff₀ hK0).2 ((mul_le_mul_of_nonneg_left hKX (by positivity)).trans_eq ?_)
      rw [←rpow_add hX0,show (99:ℝ)/100+1/100=1 by norm_num,rpow_one]
    have hh := mul_le_mul_of_nonneg_left hXX (rpow_nonneg hX0.le ((1:ℝ)/2))
    rw [←rpow_add hX0,show (1:ℝ)/2+49/100=99/100 by norm_num] at hh
    linarith only [hh,hYY,hF',one_le_rpow hX1 (by norm_num : (0:ℝ)≤1/2)]
  have hY0 : (0:ℝ)<Y := (rpow_pos_of_pos hX0 _).trans_le hY1
  have hY16 : 16*(Y:ℝ)≤X := by
    have hh := (le_div_iff₀ hK0).1 hF
    nlinarith only [hh,mul_le_mul_of_nonneg_left hK hY0.le]
  have hYX : (Y:ℝ)≤X := by linarith
  have hyq : y≤(Y:ℝ)/q := by
    apply (le_div_iff₀ hq0).2
    have hh := mul_le_mul hy.2 hq2 (Nat.cast_nonneg q : (0:ℝ)≤q) (by positivity)
    rw [←rpow_add hX0] at hh
    exact hh.trans ((rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hY1)
  have hAP' := hAP Y a q A hq hA.le hyq (hLocal Y hY1 hY16)
  have hr := hGlobal (Y:ℝ) hY0 (by simpa using hYX)
  rw [Nat.floor_natCast] at hr
  have hYXK : (Y:ℝ)/(X:ℝ)≤1/K := by
    refine (div_le_div_of_nonneg_right hF hX0.le).trans_eq ?_
    field_simp
  have hα0 : 0≤α := by dsimp [α,y]; linarith
  have hyPow := rpow_le_rpow (by positivity : 0≤(Y:ℝ)/(X:ℝ)) hYXK hα0
  have hYc := hr.trans (mul_le_mul_of_nonneg_left hyPow (by positivity))
  refine hAP'.trans ?_
  calc
    _ ≤ (D*A)*(B*((friables X y).card:ℝ)*(1/K)^α)*(1/(q:ℝ))^α*log (X:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hYc (by positivity)) (by positivity)) (log_nonneg hX1)
    _ = _ := by
      have he : (1/K)^α*(1/(q:ℝ))^α = ((q:ℝ)*K)^(-α) := by
        simp only [one_div,inv_rpow hK0.le,inv_rpow hq0.le,←rpow_neg hK0.le,←rpow_neg hq0.le]
        rw [mul_rpow hq0.le hK0.le]
        ring
      rw [←he]
      ring

end
end Patience.Sharp
