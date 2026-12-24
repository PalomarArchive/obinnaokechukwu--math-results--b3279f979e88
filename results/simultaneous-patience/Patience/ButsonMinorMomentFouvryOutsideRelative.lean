module
public import Patience.ButsonMinorMomentFouvryOutsideArcs
public import Patience.ButsonMinorPointBranches
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The broad power saving converted to the relative friable count
at the actual fixed logarithmic cutoff. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Asymptotics
noncomputable section

private theorem outside_cutoff_eventually {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop, 3≤saddleCutoff κ X ∧
      saddleCutoff κ X≤(X:ℝ)^((1:ℝ)/100) := by
  have hpow : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    exact (tendsto_pow_atTop hκ.ne').comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo := hpow.eventually (eventually_ge_atTop (3:ℝ))
  have hlog := (isLittleO_log_rpow_rpow_atTop (κ:ℝ)
    (by norm_num : 0<(1:ℝ)/100)).bound (by norm_num : (0:ℝ)<1)
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog
  filter_upwards [hlo,hc,eventually_ge_atTop (1:ℕ)] with X hlow hlogX hX
  refine ⟨hlow,?_⟩
  have hx : (1:ℝ)≤X := by exact_mod_cast hX
  have hXnn : (0:ℝ)≤X := by positivity
  unfold saddleCutoff
  change ‖(Real.log (X:ℝ))^(κ:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/100)‖ at hlogX
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) κ),
    Real.norm_of_nonneg (Real.rpow_nonneg hXnn _),one_mul] using hlogX

/-- Outside the literal height-X^(1/10) major arcs, the actual friable
wave at a fixed polylogarithmic cutoff has a relative Q-power saving. -/
theorem fouvryOutsideMajor_relative_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∀ᶠ X : ℕ in atTop, ∀ Q θ : ℝ, 0<Q → Q≤(X:ℝ) →
      θ∈smoothMinorArcs true X ((X:ℝ)^((1:ℝ)/10)) →
      ‖smoothCircleWave X (saddleCutoff κ X) θ‖≤
        (86400*(1+4*π))*((friables X (saddleCutoff κ X)).card:ℝ)*Q^(-(7:ℝ)/400) := by
  have hkR : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hkP : (0:ℝ)<κ := by linarith
  have hc : 4/(κ:ℝ)≤((7:ℝ)/200)/2 := by
    apply (div_le_iff₀ hkP).2
    nlinarith
  filter_upwards [fouvryOutsideMajor_absolute_eventual,
    outside_cutoff_eventually (by omega : 0<κ),
    minorBroad_relative_polylog_eventually (by omega : 4≤κ)
      (show 0<(7:ℝ)/200 by norm_num) hc] with X hAbs hCut hRel
  intro Q θ hQ hQX hθ
  have hC : 0≤86400*(1+4*π) := by positivity
  have hb := hRel Q _ θ hQ hQX hC (hAbs _ θ hCut.1 hCut.2 hθ)
  have he : -((7:ℝ)/200)/2= -(7:ℝ)/400 := by norm_num
  simpa only [he] using hb

end
end Patience.Sharp
