module
public import Patience.ButsonMinorMomentSpacingSmoothedBound

/-! Pointwise smoothing of the actual rational spacing kernel. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory
noncomputable section

private theorem fejer_continuous (N : ℕ) : Continuous (momentFejer N) := by
  have hcD : Continuous (momentDirichlet N) := by
    unfold momentDirichlet
    exact continuous_finsetSum _ (fun _ _ => (AddCircle.fourier _).continuous)
  unfold momentFejer
  exact continuous_const.mul (hcD.mul hcD.star)

private theorem fejer_bound {N : ℕ} (hN : 0<N) (x : UnitAddCircle) :
    ‖momentFejer N x‖≤(N:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h0 : ‖momentDirichlet N x‖≤(N:ℝ) := by
    unfold momentDirichlet
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [AddCircle.fourier_apply,Circle.norm_coe,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [momentFejer_eq_ofReal,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ hn]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2]

private theorem fejer_mul_integrable {N : ℕ} (hN : 0<N) {f : UnitAddCircle → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (z : UnitAddCircle) :
    Integrable (fun t => momentFejer N (z-t)*f t) AddCircle.haarAddCircle :=
  hf.bdd_mul ((fejer_continuous N).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun t => fejer_bound hN (z-t)))

private theorem spacing_re_apply (Q : ℕ) (X Δ : ℝ) (z : UnitAddCircle) :
    (momentSpacingKernel Q X Δ z).re =
      ∑ d : Fin Q, ∑ a : ZMod (d.val+1),
        (((d.val+1:ℕ):ℝ)⁻¹) * momentSpacingBase X Δ (z+ZMod.toAddCircle a) := by
  unfold momentSpacingKernel momentRationalTranslate
  simp only [Finset.sum_apply,Complex.re_sum,momentTranslateTerm,divisorTranslateAverage]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re]

set_option maxHeartbeats 1000000 in
/-- Enlargement by the Fejér radius gives a pointwise positive
majorant by actual convolution, for the actual rational-translate
kernel G. -/
theorem momentSpacingKernel_smooth_le {N : ℕ} (hN : 0<N) (Q : ℕ) {X Δ : ℝ}
    (hX : 0≤X) (hXN : X≤N) (z : UnitAddCircle) :
    (momentSpacingKernel Q X Δ z).re ≤ 24 *
      (∫ t : UnitAddCircle,
        momentFejer N (z-t) *
          momentSpacingKernel Q X (min (1/2) (Δ+1/(6*(N:ℝ)))) t
          ∂AddCircle.haarAddCircle).re := by
  let d' := min (1/2) (Δ+1/(6*(N:ℝ)))
  let F (t : UnitAddCircle) := (momentFejer N t).re
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hI := fejer_mul_integrable hN (momentSpacingKernel_integrable Q (Δ:=d') hX) z
  have hres : (∫ t : UnitAddCircle, momentFejer N (z-t) * momentSpacingKernel Q X d' t ∂μ).re =
      ∫ t : UnitAddCircle, F t * (momentSpacingKernel Q X d' (z-t)).re ∂μ := by
    rw [←integral_sub_left_eq_self
      (fun t => momentFejer N (z-t) * momentSpacingKernel Q X d' t) μ z]
    have hsub (t : UnitAddCircle) : z-(z-t)=t := by abel
    simp only [hsub]
    change RCLike.re (∫ t : UnitAddCircle, momentFejer N t * momentSpacingKernel Q X d' (z-t) ∂μ) = _
    have hI' : Integrable (fun t : UnitAddCircle =>
        momentFejer N t * momentSpacingKernel Q X d' (z-t)) μ := by
      simpa only [Function.comp_def,hsub] using
        (Measure.measurePreserving_sub_left μ z).integrable_comp_of_integrable hI
    rw [←integral_re hI']
    apply integral_congr_ae
    filter_upwards [] with t
    change (momentFejer N t * momentSpacingKernel Q X d' (z-t)).re = _
    rw [momentFejer_eq_ofReal N t,Complex.mul_re]
    simp only [F,momentFejer_eq_ofReal, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (momentSpacingKernel Q X Δ z).re ≤ 24 * _
  rw [hres,spacing_re_apply]
  simp_rw [spacing_re_apply Q X d',Finset.mul_sum]
  have hlocal (d : Fin Q) (a : ZMod (d.val+1)) :
      Integrable (fun t : UnitAddCircle =>
        F t * ((d.val+1:ℕ):ℝ)⁻¹ * momentSpacingBase X d' (z-t+ZMod.toAddCircle a)) μ := by
    let U := {t : UnitAddCircle | ‖z-t+ZMod.toAddCircle a‖≤d'}
    have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
    have hc : Continuous (fun t : UnitAddCircle => (1+X*‖z-t+ZMod.toAddCircle a‖)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun t => by positivity)
    have hcf : Continuous F := Complex.continuous_re.comp (fejer_continuous N)
    have hh := ((hcf.mul (continuous_const (y:=((d.val+1:ℕ):ℝ)⁻¹))).mul hc).integrable_of_hasCompactSupport (μ:=μ)
      (HasCompactSupport.of_compactSpace _)
    convert hh.indicator hU using 1
    ext t
    by_cases ht : t∈U
    · have ht' : ‖z-t+ZMod.toAddCircle a‖≤d' := ht
      simp only [momentSpacingBase,ite_eq_left ht',indicator_of_mem ht,Pi.mul_apply]
    · have ht' : ¬ ‖z-t+ZMod.toAddCircle a‖≤d' := ht
      simp only [momentSpacingBase,ite_eq_right ht',indicator_of_notMem ht,mul_zero]
  have he (t : UnitAddCircle) (d : Fin Q) (a : ZMod (d.val+1)) :
      F t * (((d.val+1:ℕ):ℝ)⁻¹ * momentSpacingBase X d' (z-t+ZMod.toAddCircle a)) =
      F t * ((d.val+1:ℕ):ℝ)⁻¹ * momentSpacingBase X d' (z-t+ZMod.toAddCircle a) := by ring
  simp_rw [he]
  rw [integral_finsetSum univ (f:=fun d t => ∑ a : ZMod (d.val+1),
      F t * ((d.val+1:ℕ):ℝ)⁻¹ * momentSpacingBase X d' (z-t+ZMod.toAddCircle a))
    (fun d _ => integrable_finsetSum univ (f:=fun a t => F t * ((d.val+1:ℕ):ℝ)⁻¹ *
      momentSpacingBase X d' (z-t+ZMod.toAddCircle a)) (fun a _ => hlocal d a))]
  rw [Finset.mul_sum]
  refine sum_le_sum (fun d _ => ?_)
  rw [integral_finsetSum univ (f:=fun a t => F t * ((d.val+1:ℕ):ℝ)⁻¹ *
      momentSpacingBase X d' (z-t+ZMod.toAddCircle a)) (fun a _ => hlocal d a),Finset.mul_sum]
  refine sum_le_sum (fun a _ => ?_)
  have hbase := momentSpacingBase_smooth_le hN hX hXN (Δ:=Δ) (z+ZMod.toAddCircle a)
  have hh := mul_le_mul_of_nonneg_left hbase (by positivity : 0≤((d.val+1:ℕ):ℝ)⁻¹)
  refine hh.trans_eq ?_
  rw [mul_left_comm,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  have hs : z+ZMod.toAddCircle a-t = z-t+ZMod.toAddCircle a := by abel
  rw [hs]
  dsimp [F,d',μ]
  ring

end
end Patience.Sharp
