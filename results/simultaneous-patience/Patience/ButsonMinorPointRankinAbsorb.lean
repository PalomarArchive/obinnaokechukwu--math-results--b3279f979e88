module
public import Patience.ButsonMinorPointFarRankin

/-! # dBT §5.2 far-scale Rankin suppression absorbs the Gaussian size

For fixed y=(log N)^κ and anchors with comparable log, exponential
suppression beats the actual square-root saddle variance. The
transfer to actual Ψ needs only the lower HT comparison at the
anchor itself, not at the far smaller count argument. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- A fixed positive multiple of log N/log y dominates twice
log log N at the fixed source cutoff. -/
theorem minorRankin_polylog_decay_factor {κ : ℕ} (hκ : 0<κ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, 1<log (N:ℝ) ∧
      exp (-(c*log (N:ℝ)/log (saddleCutoff κ N))) ≤ (log (N:ℝ))^(-2:ℤ) := by
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (c:=√(c/(2*(κ:ℝ)))) (by positivity)
  filter_upwards [hl.eventually_gt_atTop (1:ℝ),hl.eventually ht] with N hN hN'
  let w := log (N:ℝ)
  let y := saddleCutoff κ N
  let d := √(c/(2*(κ:ℝ)))
  have hw0 : 0<w := zero_lt_one.trans hN
  have hlogw : 0<log w := log_pos hN
  have hy : log y=(κ:ℝ)*log w := by
    dsimp [y,saddleCutoff,w]
    rw [Real.log_pow]
  have hLy : 0<log y := by rw [hy]; positivity
  have hR : log w ≤ d*√w := by
    change ‖log w‖≤d*‖w^((1:ℝ)/2)‖ at hN'
    rwa [Real.norm_eq_abs,abs_of_nonneg hlogw.le,← sqrt_eq_rpow,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hN'
  have hR2 : (log w)^2≤(c/(2*(κ:ℝ)))*w := by
    have h := pow_le_pow_left₀ hlogw.le hR 2
    rwa [mul_pow,Real.sq_sqrt hw0.le,show d^2=c/(2*(κ:ℝ)) from Real.sq_sqrt (by positivity)] at h
  have hc' : 2*log w≤c*w/log y := by
    apply (le_div_iff₀ hLy).2
    rw [hy]
    have h := mul_le_mul_of_nonneg_left hR2 (show (0:ℝ)≤2*(κ:ℝ) by positivity)
    have he : (2*(κ:ℝ))*((c/(2*(κ:ℝ)))*w)=c*w := by field_simp
    rw [he] at h
    nlinarith only [h]
  refine ⟨hN,?_⟩
  change exp (-(c*w/log y))≤w^(-2:ℤ)
  have he : exp (-(2*log w))=w^(-2:ℤ) := by
    rw [← rpow_intCast, rpow_def_of_pos hw0]
    norm_num [mul_comm]
  exact (exp_le_exp.mpr (neg_le_neg hc')).trans_eq he


/-- Uniform local-anchor compactness in the actual comparable-log
window. The fixed upper test compares the true finite saddle sum
with ε log N, not just with the equation at N. -/
theorem minorLocalSaddle_range_polylog {κ : ℕ} (hκ : 0<κ)
    {ε a : ℝ} (hε : 0<ε) (ha : 0<a) (haL : a<1-1/(κ:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ Y : ℝ, (N:ℝ)^ε≤Y → Y≤N →
        a≤smoothSaddle Y (saddleCutoff κ N) ∧ smoothSaddle Y (saddleCutoff κ N)≤1 := by
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ
  let b := 1-1/(2*(κ:ℝ))
  have hk1 : (1:ℝ)≤κ := by exact_mod_cast hκ
  have hb0 : 0<b := by
    dsimp [b]
    have hh := (div_lt_one (by positivity : (0:ℝ)<2*(κ:ℝ))).2 (show (1:ℝ)<2*κ by linarith)
    linarith
  have hb1 : b<1 := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<2*(κ:ℝ))]
  let D := (1-(2:ℝ)^(-b))⁻¹ * (log 4/(1-b))
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => D*log (N:ℝ)^(-(1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_div] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp hl).const_mul D)
  filter_upwards [ht.eventually_le_const hε,smoothSaddle_eventually_lower_test hκ ha haL,
    saddleCutoff_admissible hκ,eventually_ge_atTop (2:ℕ)] with N ht hla hy hN
  intro Y hYn hY
  let y := saddleCutoff κ N
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hY1 : 1<Y := (one_lt_rpow hN1 hε).trans_le hYn
  have hlog := log_pos hN1
  have hYlog : ε*log (N:ℝ)≤log Y := by
    have h := log_le_log (rpow_pos_of_pos hN0 ε) hYn
    rwa [log_rpow hN0] at h
  have hp : y^(1-b)/log (N:ℝ)=log (N:ℝ)^(-(1:ℝ)/2) := by
    dsimp [y,saddleCutoff]
    rw [← rpow_natCast,← rpow_mul hlog.le]
    have he : (κ:ℝ)*(1-b)-1=-(1:ℝ)/2 := by dsimp [b]; field_simp; ring
    rw [← he,rpow_sub hlog,rpow_one]
  have hup : saddlePrimeSum y b≤log Y := by
    have hh : D*(y^(1-b)/log (N:ℝ))≤ε := by simpa only [hp] using ht
    rw [← mul_div_assoc,div_le_iff₀ hlog] at hh
    exact (saddlePrimeSum_upper_fixed hb0 hb1 hy.1).trans (hh.trans hYlog)
  refine ⟨hla.trans (smoothSaddle_antitone_first hY1 hY hy.1),?_⟩
  have hβ : smoothSaddle Y y≤b := by
    by_contra! h
    obtain ⟨hα,he⟩ := smoothSaddle_spec hY1 hy.1
    have hlt := (saddlePrimeSum_strictAntiOn hy.1) hb0 hα h
    rw [he] at hlt
    exact (not_lt_of_ge hup) hlt
  exact hβ.trans hb1.le

/-- The far actual Ψ upper comparison, conditional only on the
usual actual lower HT bound at the comparable-log anchor. -/
theorem minorFarRankin_polylog_scale_of_anchor_lower {κ : ℕ} (hκ : 2≤κ)
    {η ε : ℝ} (hη : η<1) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ Y t B : ℝ, (N:ℝ)^ε≤Y → Y≤N → 0<t → t≤Y^η → 0≤B →
        friableSaddleMainModel Y y≤B*friableCountReal Y y →
        friableCountReal t y ≤ (C*B)*friableCountReal Y y*(t/Y)^(smoothSaddle Y y) := by
  obtain ⟨D,hD,hvar⟩ := friableSaddleVariance_polylog_range hκ hε
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hk2 : (2:ℝ)≤κ := by exact_mod_cast hκ
  let a : ℝ := 1-3/(2*(κ:ℝ))
  have ha : 0<a := by
    dsimp [a]
    have hh := (div_lt_one (by positivity : (0:ℝ)<2*(κ:ℝ))).2 (show (3:ℝ)<2*κ by linarith)
    linarith
  have haL : a<1-1/(κ:ℝ) := by
    dsimp [a]
    have hh := (div_lt_div_iff₀ hk0 (by positivity : (0:ℝ)<2*κ)).2
      (show (1:ℝ)*(2*κ)<3*κ by linarith)
    linarith
  have ha1 : a<1 := haL.trans (by linarith [div_pos (show (0:ℝ)<1 by norm_num) hk0])
  let P := (1-(2:ℝ)^(-a))⁻¹
  have hP : 0<P := inv_pos.mpr
    (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)))
  let c := ε*(1-η)^2/(4*P)
  have hc : 0<c := by dsimp [c]; positivity
  let W := √(2*π*D)
  have hW : 0<W := sqrt_pos.mpr (by positivity)
  refine ⟨W,hW,?_⟩
  -- The compact range for the local saddle is obtained with the
  -- same elementary tests as the true variance range lemma.
  have hRange := minorLocalSaddle_range_polylog hk hε ha haL
  filter_upwards [hvar,minorRankin_polylog_decay_factor hk hc,saddleCutoff_admissible hk,hRange,
     eventually_ge_atTop (2:ℕ)] with N hv hd hy hRange hN
  dsimp only
  intro Y t B hYN hY hT htY hB hmodel
  let y := saddleCutoff κ N
  let α := smoothSaddle Y y
  let ρ := (1-η)/(2*P*log y)
  let K := (1-η)/2*log Y
  obtain ⟨hw,hexp⟩ := hd
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hY1 := (one_lt_rpow hN1 hε).trans_le hYN
  have hY0 := zero_lt_one.trans hY1
  have hy0 : 0<y := by linarith [hy.1]
  have hLy : 0<log y := log_pos (by linarith [hy.1])
  have hLY := log_pos hY1
  have hLYN : log Y≤log (N:ℝ) := log_le_log hY0 hY
  have hLyN : log y≤log (N:ℝ) := log_le_log hy0 hy.2
  have hlogN := log_pos hN1
  obtain ⟨haα,hα1⟩ := hRange Y hYN hY
  have hα0 : 0<α := ha.trans_le haα
  have hcomp : ε*log (N:ℝ)≤log Y := by
    have h := log_le_log (rpow_pos_of_pos hN0 ε) hYN
    rwa [log_rpow hN0] at h
  have hK : c*log (N:ℝ)/log y ≤ K*ρ := by
    have he : K*ρ = ((1-η)^2/(4*P))*log Y/log y := by
      dsimp [K,ρ]; ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hLy.le
    have h := mul_le_mul_of_nonneg_left hcomp (by positivity : 0≤(1-η)^2/(4*P))
    exact (show c*log (N:ℝ)=((1-η)^2/(4*P))*(ε*log (N:ℝ)) by dsimp [c]; ring).le.trans h
  have hdec : exp (-(K*ρ))≤(log (N:ℝ))^(-2:ℤ) :=
    (exp_le_exp.mpr (neg_le_neg hK)).trans hexp
  have hvar' := (hv Y hYN hY).2
  have hV : √(2*π*friableSaddleVariance y α)≤ W*log (N:ℝ) := by
    have he : W*log (N:ℝ)=√((2*π*D)*(log (N:ℝ))^2) := by
      dsimp [W]
      rw [sqrt_mul (x:=2*π*D) (by positivity),sqrt_sq hlogN.le]
    rw [he]
    apply sqrt_le_sqrt
    have hh := mul_le_mul hLYN hLyN hLy.le hlogN.le
    nlinarith only [mul_le_mul_of_nonneg_left hvar' (by positivity : 0≤2*π),
      mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*π*D)]
  have hF : (α*√(2*π*friableSaddleVariance y α))*exp (-(K*ρ))≤W := by
    calc
      _ ≤ (1*(W*log (N:ℝ)))*(log (N:ℝ))^(-2:ℤ) := by
        exact mul_le_mul (mul_le_mul hα1 hV (by positivity) (by norm_num)) hdec
          (by positivity) (by positivity)
      _ = W*(1/log (N:ℝ)) := by
        rw [show (-2:ℤ)=-(2:ℤ) by norm_num,zpow_neg]
        field_simp
      _ ≤ W := by
        exact (mul_le_mul_of_nonneg_left ((div_le_one hlogN).2 hw.le) hW.le).trans_eq (mul_one _)
  have hs := minorFarRankin_count_saving hT hY1 hy.1 ha haα hη htY
  change friableCountReal t y≤(t^α*friableRealZeta y α)*exp (-(K*ρ)) at hs
  have hZ : 0<α*√(2*π*friableSaddleVariance y α) := by
    exact mul_pos hα0 (sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) pi_pos)
      (friableSaddleVariance_pos hy.1 hα0)))
  have he : (t^α*friableRealZeta y α)*exp (-(K*ρ)) =
    ((α*√(2*π*friableSaddleVariance y α))*exp (-(K*ρ))) *
      friableSaddleMainModel Y y*(t/Y)^α := by
    unfold friableSaddleMainModel
    dsimp only
    change _ = _*(Y^α*friableRealZeta y α/(α*√(2*π*friableSaddleVariance y α)))*(t/Y)^α
    rw [div_rpow hT.le hY0.le]
    have hYp : Y^α≠0 := (rpow_pos_of_pos hY0 _).ne'
    field_simp [(mul_ne_zero_iff.mp hZ.ne').2,hα0.ne',hYp]
    rw [mul_div_cancel_right₀ _ (mul_ne_zero_iff.mp hZ.ne').2]
  rw [he] at hs
  refine hs.trans ?_
  have hw := mul_le_mul hF hmodel (friableSaddleMainModel_pos hY1 hy.1).le hW.le
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by ring)

end
end Patience.Sharp
