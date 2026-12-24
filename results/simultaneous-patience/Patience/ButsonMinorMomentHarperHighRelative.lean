module
public import Patience.ButsonMinorMomentHarperLocalWeight
public import Patience.ButsonMinorMomentDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Harper §4: the high-denominator absolute saving is negligible
at the actual local friable density, uniformly over dyadic rows. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The dyadic scales used by the discrepancy inequality have
enough genuine friable numbers that the absolute high-harmonic
loss fits within its reciprocal-height density error. -/
theorem harperHighRelative_eventually {κ : ℕ} (hκ : 256≤κ) :
    ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ M J : ℕ, (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) →
        ((M:ℝ)/(X:ℝ)^((3:ℝ)/20))*log (X:ℝ) ≤
          2*((friables (2*M) y).card:ℝ)/((J:ℝ)+1) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (friables_polylog_power_lower (show 4≤κ by omega))
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hr : Tendsto (fun X : ℕ => (X:ℝ)^((97:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<97/100)).comp ht
  have hl := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ)<1/40)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hr.eventually_ge_atTop (max (B:ℝ) 2),ht.eventually hl,
    eventually_ge_atTop (2:ℕ)] with X hbound hlog hX
  dsimp only
  intro M J hM hMX hJ
  let y := saddleCutoff κ X
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hX1 : (1:ℝ)≤X := by linarith
  have hX0 : (0:ℝ)<X := by linarith
  have hM2 : (2:ℝ)≤M := (le_max_right _ _).trans (hbound.trans hM)
  have hM1 : (1:ℝ)≤M := by linarith
  have hM0 : (0:ℝ)<M := by linarith
  have hBM : B≤M := by exact_mod_cast (le_max_left (B:ℝ) 2 |>.trans (hbound.trans hM))
  have hMX' : (M:ℝ)≤X := by exact_mod_cast (show M≤X by omega)
  have hsmall : (log (M:ℝ))^κ≤y := by
    dsimp [y,saddleCutoff]
    exact pow_le_pow_left₀ (log_nonneg hM1) (log_le_log hM0 hMX') κ
  have hsubset : friables M ((log (M:ℝ))^κ) ⊆ friables (2*M) y := by
    intro m hm
    obtain ⟨hm,hm0,hf⟩ := mem_friables_iff.mp hm
    exact mem_friables_iff.mpr ⟨by omega,hm0,fun p hp hd => (hf p hp hd).trans hsmall⟩
  have hcnt : (M:ℝ)^(1-(4/(κ:ℝ)))≤((friables (2*M) y).card:ℝ) :=
    (hB M hBM).trans (by exact_mod_cast card_le_card hsubset)
  have hκR : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hκ0 : (0:ℝ)<κ := by linarith
  have hexp : -((3:ℝ)/40)≤ -(4/(κ:ℝ)) := by
    have hh : 4/(κ:ℝ)≤(3:ℝ)/40 := (div_le_iff₀ hκ0).2 (by linarith)
    linarith
  have hcount : (M:ℝ)*(X:ℝ)^(-(3:ℝ)/40)≤((friables (2*M) y).card:ℝ) := by
    refine le_trans ?_ hcnt
    calc
      _ ≤ (M:ℝ)*(M:ℝ)^(-(3:ℝ)/40) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hM0 hMX' (by norm_num)) hM0.le
      _ = (M:ℝ)^(1-(3:ℝ)/40) := by
        nth_rw 1 [←rpow_one (M:ℝ)]
        rw [←rpow_add hM0]
        ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le hM1 (by linarith only [hexp])
  have hJ' : (J:ℝ)+1≤2*(X:ℝ)^((1:ℝ)/20) := by
    linarith [one_le_rpow hX1 (by norm_num : (0:ℝ)≤1/20)]
  have hlog' : log (X:ℝ)≤(X:ℝ)^((1:ℝ)/40) := by
    change ‖(log (X:ℝ))^(1:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/40)‖ at hlog
    rwa [rpow_one,Real.norm_of_nonneg (log_nonneg hX1),
      Real.norm_of_nonneg (rpow_nonneg hX0.le _),one_mul] at hlog
  apply (le_div_iff₀ (show (0:ℝ)<(J:ℝ)+1 by positivity)).2
  calc
    _ ≤ ((M:ℝ)/(X:ℝ)^((3:ℝ)/20))*(X:ℝ)^((1:ℝ)/40) *
        (2*(X:ℝ)^((1:ℝ)/20)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog' (by positivity))
        hJ' (by positivity) (by positivity)
    _ = 2*((M:ℝ)*(X:ℝ)^(-(3:ℝ)/40)) := by
      have he : (X:ℝ)^((1:ℝ)/40)*(X:ℝ)^((1:ℝ)/20)/(X:ℝ)^((3:ℝ)/20) =
          (X:ℝ)^(-(3:ℝ)/40) := by rw [←rpow_add hX0,←rpow_sub hX0]; norm_num
      rw [←he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by norm_num)

end
end Patience.Sharp
