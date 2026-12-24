module
public import Patience.ButsonMajorEstimate

/-! # Literal Lemma 8.5 from the wave estimate, at fixed polylog cutoffs -/

@[expose] public section
namespace Patience.Sharp
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

private theorem smoothMajor_source_error_reciprocal {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop,
      (log (N:ℝ))⁻¹ ≤ threeSmoothErrorScale κ N ∧ threeSmoothErrorScale κ N≤1 := by
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := tendsto_log_atTop.comp hlog
  have hr : Tendsto (fun N : ℕ => (κ:ℝ)*(log (log (N:ℝ))/log (N:ℝ))) atTop (𝓝 0) :=
    by simpa using (((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog).const_mul (κ:ℝ))
  have hK : (1:ℝ)≤κ := by exact_mod_cast hκ
  have hE : 0 < (exp 1)⁻¹ := inv_pos.mpr (exp_pos _)
  filter_upwards [hlog.eventually_gt_atTop 1, hloglog.eventually_ge_atTop 1,
    hr.eventually_lt_const hE, (threeSmoothErrorScale_tendsto hκ).eventually_lt_const
      (by norm_num : (0:ℝ)<1)] with N hN hL hR hU
  let L := log (N:ℝ)
  let v := (κ:ℝ)*log L
  let u := L/v
  have hL₀ : 0<L := zero_lt_one.trans hN
  have hv : 1≤v := by
    unfold v
    exact one_le_mul_of_one_le_of_one_le hK hL
  have hv₀ : 0<v := zero_lt_one.trans_le hv
  have hR' : v/L < (exp 1)⁻¹ := by simpa only [v,L,mul_div_assoc] using hR
  have hu : exp 1 < u := by
    apply (lt_div_iff₀ hv₀).mpr
    have hh := (div_lt_iff₀ hL₀).mp hR'
    have hh' := mul_lt_mul_of_pos_left hh (exp_pos 1)
    have heq : exp 1 * ((exp 1)⁻¹ * L) = L := by
      rw [← mul_assoc,mul_inv_cancel₀ (exp_pos 1).ne',one_mul]
    rwa [heq] at hh'
  have hu' : 1≤u := ((one_lt_exp_iff.mpr zero_lt_one).trans hu).le
  have hvL : v≤L := by simpa [u] using (le_div_iff₀ hv₀).mp hu'
  have hlogu : 1≤log (1+u) := by
    calc
      1 = log (exp 1) := (log_exp _).symm
      _ ≤ _ := log_le_log (exp_pos 1) (hu.le.trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨?_,hU.le⟩
  dsimp [threeSmoothErrorScale]
  rw [log_pow]
  change L⁻¹ ≤ min (1/u) (log (1+u)/v)
  refine le_min ?_ ?_
  · rw [show 1/u=v/L by exact one_div_div _ _, ← one_div]
    exact div_le_div_of_nonneg_right hv hL₀.le
  · rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hv₀ hvL).trans
      (div_le_div_of_nonneg_right hlogu hv₀.le)

private theorem smoothMajor_cutoff_disjoint (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*(saddleCutoff A N)^2<(N:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2*(A:ℝ)) (by norm_num : (0:ℝ)<1)).bound
    (c:=1/4) (by norm_num)
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually h, hl.eventually_gt_atTop 1, eventually_ge_atTop (2:ℕ)]
    with N hn hL hN
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL' : 0≤log (N:ℝ) := zero_le_one.trans hL.le
  have hQ : ((saddleCutoff A N)^2 : ℝ) = (log (N:ℝ))^(2*(A:ℝ)) := by
    unfold saddleCutoff
    rw [← rpow_natCast (log (N:ℝ)) A, ← rpow_natCast, ← rpow_mul hL', mul_comm]
    norm_num
  rw [hQ]
  have hn' : (log (N:ℝ))^(2*(A:ℝ))≤(1/4)*(N:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hL' _),rpow_one,abs_of_pos hN'] using hn
  linarith

private theorem smoothMajor_rescale {N : ℕ} {Q α y E : ℝ} (hN : 0<N)
    (h : ‖(∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ) -
      (N:ℂ)⁻¹*smoothSourceArchFactor α*smoothSourceArithmeticFactor N α y‖ ≤ E/N) :
    ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
      (smoothCircleScale N y:ℂ)*smoothSourceArchFactor α*smoothSourceArithmeticFactor N α y‖ ≤
      smoothCircleScale N y*E := by
  let Ψ : ℝ := (friables N y).card
  have hΨ : 0<Ψ := by unfold Ψ; exact_mod_cast friable_count_pos hN y
  have hΨ₀ : (Ψ:ℂ)^3≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hΨ.ne')
  have hcast : ((friables N y).card:ℂ)=(Ψ:ℂ) := by simp [Ψ]
  have hI : (∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ) *
      (Ψ:ℂ)^3 = ∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ := by
    simp_rw [smoothMajorNormalizedIntegrand_eq_div,hcast]
    rw [← integral_mul_const]
    simp_rw [div_mul_cancel₀ _ hΨ₀]
  let A := smoothSourceArchFactor α
  let S := smoothSourceArithmeticFactor N α y
  let I := ∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ
  have hnorm : ‖(Ψ:ℂ)^3‖ = Ψ^3 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΨ]
  have H : ‖(I-(N:ℂ)⁻¹*A*S)*(Ψ:ℂ)^3‖ ≤ (E/N)*Ψ^3 := by
    rw [norm_mul,hnorm]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hΨ.le 3)
  unfold I at H
  rw [sub_mul,hI] at H
  have hScale : (smoothCircleScale N y:ℂ) = (Ψ:ℂ)^3*(N:ℂ)⁻¹ := by
    unfold smoothCircleScale
    push_cast
    rw [div_eq_mul_inv]
    rfl
  change ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
    (smoothCircleScale N y:ℂ)*A*S‖ ≤ smoothCircleScale N y*E
  rw [hScale]
  convert H using 1
  · congr 1
    ring
  · unfold smoothCircleScale
    change Ψ^3/(N:ℝ)*E = _
    ring


/-- Actual Lemma 8.5 follows from the narrower Thm 2.1 pointwise
approximation. The source wave error uses the literal `u_y⁻¹`. -/
theorem smoothSourceMajorEstimate_of_wave {κ A : ℕ} {b ε K : ℝ}
    (hκ : 0<κ) (hA : 0<A) (he : 0<ε) (hb : 2+3*ε<3*b)
    (ht : 5+3*ε<6*b) (hκb : b<1-1/(κ:ℝ))
    (hAQ : (A:ℝ)*(2-3*b+3*ε)≤ -1) (hK : 0≤K)
    (hw : ∀ᶠ N : ℕ in atTop,
      SmoothMajorWaveApprox N (saddleCutoff A N) (smoothSaddle N (saddleCutoff κ N))
        (saddleCutoff κ N) (threeSmoothErrorScale κ N) K ε) :
    ∃ C : ℝ, 0<C ∧ SmoothSourceMajorEstimate κ A C := by
  have hb₀ : 0<b := by linarith
  have hκ' : (0:ℝ)<κ := by exact_mod_cast hκ
  have hb₁ : b≤1 := by linarith [div_pos (show (0:ℝ)<1 by norm_num) hκ']
  have h1 : 1-1/(κ:ℝ)<(1+ (1-1/(κ:ℝ)))/2 := by
    linarith [div_pos (show (0:ℝ)<1 by norm_num) hκ']
  have h2 : (1+ (1-1/(κ:ℝ)))/2<1 := by
    linarith [div_pos (show (0:ℝ)<1 by norm_num) hκ']
  obtain ⟨M,hM,hfull⟩ := smoothMajor_full_assembly he hb ht hb₁ hK
  refine ⟨2*M,by positivity,?_⟩
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [saddleCutoff_admissible hA,smoothMajor_cutoff_disjoint A,
    smoothSaddle_eventually_lower_test hκ hb₀ hκb,
    smoothSaddle_eventually_upper_test hκ (by linarith) h2 h1,
    smoothMajor_source_error_reciprocal hκ,hlog.eventually_gt_atTop 1,
    eventually_ge_atTop (2:ℕ),hw] with N hQ hsep ha htop hU hL hN hwN
  let α := smoothSaddle N (saddleCutoff κ N)
  let Q := saddleCutoff A N
  let U := threeSmoothErrorScale κ N
  have hU₀ : 0≤U := (inv_nonneg.mpr (zero_le_one.trans hL.le)).trans hU.1
  have hNpos : 0<N := by omega
  have hpow : Q^(2-3*α+3*ε) ≤ U := by
    apply le_trans _ hU.1
    unfold Q saddleCutoff
    rw [← rpow_natCast (log (N:ℝ)) A, ← rpow_mul (zero_le_one.trans hL.le), ← rpow_neg_one]
    apply rpow_le_rpow_of_exponent_le hL.le
    exact (mul_le_mul_of_nonneg_left (by dsimp [α]; linarith) (by positivity)).trans hAQ
  have H := hfull N Q α (saddleCutoff κ N) U hNpos hQ.1 hsep ha (htop.trans h2.le) hU₀ hU.2 hwN
  apply smoothMajor_rescale hNpos
  refine H.trans ?_
  calc
    _ ≤ M/(N:ℝ)*(U+U) := mul_le_mul_of_nonneg_left (add_le_add_right hpow U) (by positivity)
    _ = _ := by change M/(N:ℝ)*(U+U) = (2*M*U)/(N:ℝ); ring

end
end Patience.Sharp
