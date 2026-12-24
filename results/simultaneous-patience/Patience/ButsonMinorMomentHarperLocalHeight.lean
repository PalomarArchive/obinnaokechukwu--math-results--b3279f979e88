module
public import Patience.ButsonMinorMomentHarperLocalWindow
public import Patience.ButsonMinorMomentDiscrepancyPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The literal reduced-height window for Harper's lower row
denominators, at both endpoints of the dyadic friable wave. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- Lower harmonic denominator q′ < X^.45 and the original
Dirichlet phase window guarantee Harper's square condition, at
every actual local summation scale W in [X^.97,X]. -/
theorem harperLocalHarmonic_height_eventually {κ : ℕ} :
    ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (W q q' J j : ℕ) (η : ℝ),
        (X:ℝ)^((97:ℝ)/100)≤W → W≤X → 0<q → q'≤q →
        (q':ℝ)≤(X:ℝ)^((9:ℝ)/20) →
        (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) → j≤J →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        let H := (q':ℝ)*(1+|((j:ℝ)*η)*(W:ℝ)|)
        H≤2*(X:ℝ)^((9:ℝ)/20) ∧ 4*H^2*y^3≤W := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((κ*3:ℕ):ℝ)
    (by norm_num : (0:ℝ)<3/50)).bound (c:=1/16) (by norm_num)
  filter_upwards [ht.eventually hsmall,eventually_ge_atTop (2:ℕ)] with X hsmall hX
  dsimp only
  intro W q q' J j η hW hWX hq hq'q hq' hJ hj hη
  let H := (q':ℝ)*(1+|((j:ℝ)*η)*(W:ℝ)|)
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)<X := by linarith
  have hX1 : (1:ℝ)≤X := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hWX' : (W:ℝ)≤X := by exact_mod_cast hWX
  have hj' : (j:ℝ)≤(X:ℝ)^((1:ℝ)/20) := (by exact_mod_cast hj : (j:ℝ)≤J).trans hJ
  have hphase : (q':ℝ)*|((j:ℝ)*η)*(W:ℝ)|≤(X:ℝ)^((9:ℝ)/20) := by
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j),abs_of_nonneg (Nat.cast_nonneg W : (0:ℝ)≤W)]
    calc
      _ ≤ (q:ℝ)*(((X:ℝ)^((1:ℝ)/20)*(1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5))))*(X:ℝ)) := by
        have hjη := mul_le_mul hj' hη (abs_nonneg η) (rpow_nonneg hX0.le _)
        exact mul_le_mul (by exact_mod_cast hq'q)
          (mul_le_mul hjη hWX' (Nat.cast_nonneg W) (by positivity))
          (by positivity) hq0.le
      _ = ((X:ℝ)^((1:ℝ)/20)*(X:ℝ)) / (X:ℝ)^((3:ℝ)/5) := by field_simp
      _ = _ := by
        nth_rw 2 [←rpow_one (X:ℝ)]
        rw [←rpow_add hX0,←rpow_sub hX0]
        norm_num
  have hH : H≤2*(X:ℝ)^((9:ℝ)/20) := by dsimp [H]; rw [mul_add,mul_one]; linarith
  have hHy : (saddleCutoff κ X)^3≤(X:ℝ)^((3:ℝ)/50)/16 := by
    change ‖(log (X:ℝ))^((κ*3:ℕ):ℝ)‖≤(1/16)*‖(X:ℝ)^((3:ℝ)/50)‖ at hsmall
    rw [rpow_natCast,pow_mul] at hsmall
    change ‖(saddleCutoff κ X)^3‖≤(1/16)*‖(X:ℝ)^((3:ℝ)/50)‖ at hsmall
    have hy0 : 0≤saddleCutoff κ X := pow_nonneg (log_nonneg hX1) _
    rw [Real.norm_of_nonneg (pow_nonneg hy0 3),
      Real.norm_of_nonneg (rpow_nonneg hX0.le _)] at hsmall
    linarith
  refine ⟨hH,?_⟩
  have hH0 : 0≤H := by dsimp [H]; positivity
  have hsq := pow_le_pow_left₀ hH0 hH 2
  calc
    _ ≤ 4*((2*(X:ℝ)^((9:ℝ)/20))^2)*((X:ℝ)^((3:ℝ)/50)/16) := by
      have hy0 : 0≤saddleCutoff κ X := pow_nonneg (log_nonneg hX1) _
      have hh := mul_le_mul hsq hHy (pow_nonneg hy0 3) (sq_nonneg (2*(X:ℝ)^((9:ℝ)/20)))
      nlinarith only [hh]
    _ = (X:ℝ)^((24:ℝ)/25) := by
      have he2 : ((X:ℝ)^((9:ℝ)/20))^2 = (X:ℝ)^((9:ℝ)/20*2) := by
        rw [←rpow_natCast,←rpow_mul hX0.le]
        norm_num
      rw [mul_pow,he2]
      have he : (X:ℝ)^((9:ℝ)/20*2)*(X:ℝ)^((3:ℝ)/50)=(X:ℝ)^((24:ℝ)/25) := by
        rw [←rpow_add hX0]; norm_num
      rw [←he]
      ring
    _ ≤ _ := (rpow_le_rpow_of_exponent_le hX1 (by norm_num : (24:ℝ)/25≤97/100)).trans hW

end
end Patience.Sharp
