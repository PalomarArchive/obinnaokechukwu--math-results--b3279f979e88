module
public import Patience.ButsonMinorPointSaddleModel
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # The exact real saddle parameter derivative in the log-size variable

This is the degree-one counting model identity `α'(u)=-log(y)/φ₂`
in de la Bretèche–Tenenbaum, Ramanujan J. 9 (2005), §§3,5.2,
prior to quantitative estimates of the higher log derivatives. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set
open scoped Topology
noncomputable section

/-- α(u)=α(y^u,y), before any approximation of the smooth count. -/
def friableSaddleLogSize (y u : ℝ) : ℝ := smoothSaddle (y^u) y

theorem friableSaddleLogSize_spec {y u : ℝ} (hy : 2≤y) (hu : 0<u) :
    0<friableSaddleLogSize y u ∧
      saddlePrimeSum y (friableSaddleLogSize y u)=u*log y := by
  have hy' : 1<y := by linarith
  have hh := smoothSaddle_spec (one_lt_rpow hy' hu) hy
  simpa only [friableSaddleLogSize,log_rpow (zero_lt_one.trans hy')] using hh

/-- Continuity of the actual saddle root is proved via the strict
monotone exact defining sum, not assumed as a model property. -/
theorem continuousAt_friableSaddleLogSize {y u : ℝ} (hy : 2≤y) (hu : 0<u) :
    ContinuousAt (friableSaddleLogSize y) u := by
  let g := friableSaddleLogSize y
  let f (t : ℝ) := t*log y
  have ht : Tendsto f (𝓝 u) (𝓝 (f u)) := (continuous_id.mul continuous_const).continuousAt
  have ha := (friableSaddleLogSize_spec hy hu).1
  have he : saddlePrimeSum y (g u) = f u := (friableSaddleLogSize_spec hy hu).2
  have hs := saddlePrimeSum_strictAntiOn hy
  change Tendsto g (𝓝 u) (𝓝 (g u))
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases hb0 : 0<b
    · have hm : f u<saddlePrimeSum y b := he ▸ hs hb0 ha hb
      filter_upwards [eventually_gt_nhds hu,ht.eventually_lt_const hm] with v hv hv'
      obtain ⟨hg,hg'⟩ := friableSaddleLogSize_spec hy hv
      by_contra! heq
      apply not_le_of_gt hv'
      change saddlePrimeSum y (g v)=f v at hg'
      rw [← hg']
      exact hs.antitoneOn hg hb0 heq
    · filter_upwards [eventually_gt_nhds hu] with v hv
      exact (le_of_not_gt hb0).trans_lt (friableSaddleLogSize_spec hy hv).1
  · intro b hb
    have hb0 := ha.trans hb
    have hm : saddlePrimeSum y b<f u := he ▸ hs ha hb0 hb
    filter_upwards [eventually_gt_nhds hu,ht.eventually_const_lt hm] with v hv hv'
    obtain ⟨hg,hg'⟩ := friableSaddleLogSize_spec hy hv
    by_contra! heq
    apply not_le_of_gt hv'
    change saddlePrimeSum y (g v)=f v at hg'
    rw [← hg']
    exact hs.antitoneOn hb0 hg heq

theorem hasDerivAt_friableSaddleLogSize {y u : ℝ} (hy : 2≤y) (hu : 0<u) :
    HasDerivAt (friableSaddleLogSize y)
      (-log y/friableSaddleVariance y (friableSaddleLogSize y u)) u := by
  let g := friableSaddleLogSize y
  let f (s : ℝ) := saddlePrimeSum y s / log y
  have hy' : 1<y := by linarith
  have hl := (log_pos hy').ne'
  have hgu := (friableSaddleLogSize_spec hy hu).1
  have hf : HasDerivAt f (-friableSaddleVariance y (g u)/log y) (g u) :=
    (hasDerivAt_saddlePrimeSum y hgu).div_const _
  have hv : 0<friableSaddleVariance y (g u) := friableSaddleVariance_pos hy hgu
  have hi : ∀ᶠ v in 𝓝 u, f (g v)=v := by
    filter_upwards [eventually_gt_nhds hu] with v h
    change saddlePrimeSum y (friableSaddleLogSize y v)/log y=v
    rw [(friableSaddleLogSize_spec hy h).2,mul_div_cancel_right₀ _ hl]
  have hh := HasDerivAt.of_local_left_inverse (continuousAt_friableSaddleLogSize hy hu)
    hf (div_ne_zero (neg_ne_zero.mpr hv.ne') hl) hi
  convert hh using 1
  change -log y/friableSaddleVariance y (g u)=
    (-friableSaddleVariance y (g u)/log y)⁻¹
  field_simp [hv.ne',hl]

end
end Patience.Sharp
