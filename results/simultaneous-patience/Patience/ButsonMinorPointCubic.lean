module
public import Patience.ButsonMinorPointFixedPolylog
public import Patience.ButsonAnalyticArcs

/-! # Cubic minor-arc input at the true fixed logarithmic cutoff
Only the moment estimate is a premise. The pointwise estimate now
comes from the actual medium and exterior source proofs. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Any fixed Q=(log X)^A with A≥32 supplies the exact source
relative minor-arc integral once the true 29/10 moment is bounded. -/
theorem smooth_minor_fixed_polylog_of_moment {κ A : ℕ} (hκ : 256≤κ) (hA : 32≤A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let Q := (log (X:ℝ))^A
      ∀ M : ℝ, 0≤M →
        (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave X y θ‖^((29:ℝ)/10)) ≤
          M*((friables X y).card:ℝ)^((29:ℝ)/10)/X →
        (∫ θ in smoothMinorArcs true X Q, ‖smoothCircleWave X y θ‖^3)≤
          smoothCircleScale X y*((C*M)*Q^(-(7:ℝ)/4000)) := by
  obtain ⟨D,hD,hPoint⟩ := smoothCircleWave_minor_fixed_polylog_saving hκ
  have hD' : 0<D^((1:ℝ)/10) := rpow_pos_of_pos hD _
  refine ⟨D^((1:ℝ)/10),hD',?_⟩
  have hX : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hX
  have hpow := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (c:=1) (by norm_num)
  filter_upwards [hPoint,hl.eventually_ge_atTop 1,hX.eventually hpow,
    eventually_ge_atTop (1:ℕ)] with X hPoint hl hQx hX
  dsimp only
  intro M _hM hmoment
  let Q := (log (X:ℝ))^A
  let y := saddleCutoff κ X
  have hQ0 : 0<Q := by dsimp [Q]; exact pow_pos (zero_lt_one.trans_le hl) _
  have hQ1 : (log (X:ℝ))^32≤Q := pow_le_pow_right₀ hl hA
  have hX0 : (0:ℝ)≤X := by positivity
  have hQX : Q≤X := by
    change ‖log (X:ℝ)^(A:ℝ)‖≤1*‖(X:ℝ)^(1:ℝ)‖ at hQx
    simp only [rpow_natCast,Real.norm_eq_abs,rpow_one] at hQx
    rw [abs_of_nonneg (show 0 ≤ log (X : ℝ) ^ A from pow_nonneg (zero_le_one.trans hl) _),
      abs_of_nonneg hX0,one_mul] at hQx
    exact hQx
  have ht := smooth_minor_estimate_of_source_bounds X y Q D M (7/400)
    hQ0 hD.le (fun θ hθ => by simpa only [show -(7:ℝ)/400= -(7/400) by ring] using hPoint Q θ hQ1 hQX hθ) hmoment
  simpa only [show -(7:ℝ)/400= -(7/400) by ring,
    show -(7/400:ℝ)/10= -(7:ℝ)/4000 by ring] using ht

end
end Patience.Sharp
