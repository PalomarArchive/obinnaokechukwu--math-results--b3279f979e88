module
public import Patience.ButsonMajorPerronCountLimit
public import Patience.ButsonMajorPerronPolylogRange

/-! # The actual HT saddle main term on the fixed-polylog window -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The literal count/main-term ratio tends to one along every point
in the comparable-log window, keeping the original cutoff fixed. -/
theorem friableCountReal_polylog_ratio_tendsto {κ : ℕ} (hκ : 8≤κ) {δ : ℝ} (hδ : 0<δ)
    (x : ℕ → ℝ) (hx : ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ≤x n ∧ x n≤n) :
    Tendsto (fun n => friableCountReal (x n) (saddleCutoff κ n)/
      friableSaddleMainModel (x n) (saddleCutoff κ n)) atTop (𝓝 1) := by
  let L (n : ℕ) := log (n:ℝ)
  let y := saddleCutoff κ
  let T (n : ℕ) := (L n)^4
  let a (n : ℕ) := smoothSaddle (x n) (y n)
  let V (n : ℕ) := smoothPerronRealVariance (y n) (a n)
  let W (n : ℕ) := log (y n)
  have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto y atTop atTop := by
    change Tendsto (fun n => (L n)^κ) atTop atTop
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hL
  have hW : Tendsto W atTop atTop := tendsto_log_atTop.comp hY
  have hInv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hWL : Tendsto (fun n => W n/L n) atTop (𝓝 0) := by
    have hLogRatio : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero)
    have he : ∀ᶠ n : ℕ in atTop, (κ:ℝ)*(log (L n)/L n)=W n/L n := by
      filter_upwards [] with n
      unfold W y saddleCutoff L
      rw [Real.log_pow,← mul_div_assoc]
    have H : Tendsto (fun n => (κ:ℝ)*(log (L n)/L n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using ((hLogRatio.comp hL).const_mul (κ:ℝ))
    exact H.congr' he
  obtain ⟨b,hb,hbracket⟩ := smoothSaddle_polylog_window hκ hδ
  obtain ⟨C,hC,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hδ
  have hp : ∀ᶠ n : ℕ in atTop, 1<x n ∧ 2≤y n ∧ 1≤W n ∧ (1/2:ℝ)≤a n ∧ a n≤b ∧
      1≤L n ∧ (δ*L n)*W n/4≤V n ∧ V n≤C*L n*W n ∧ W n≤L n := by
    filter_upwards [hx,hbracket,hV,eventually_ge_atTop (2:ℕ),hY.eventually_ge_atTop 2,
      hW.eventually_ge_atTop 1,hL.eventually_ge_atTop 1,
      hWL.eventually_le_const (show (0:ℝ)<1 by norm_num)]
      with n hn ha hv hn₂ hy hw hl hwl
    have hn₁ : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hx₁ : 1<x n := (one_lt_rpow hn₁ hδ).trans_le hn.1
    have hLX : δ*L n≤log (x n) := by
      have hh := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hn₁) _) hn.1
      rwa [log_rpow (zero_lt_one.trans hn₁)] at hh
    have hXL : log (x n)≤L n := log_le_log (zero_lt_one.trans hx₁) hn.2
    have H := hv (x n) hn.1 hn.2
    have hbnds := ha (x n) hn.1 hn.2
    have hVe : V n=friableSaddleVariance (y n) (a n) :=
      smoothPerronRealVariance_eq_friableSaddleVariance _ _
    refine ⟨hx₁,hy,hw,hbnds.1,hbnds.2,hl,?_,?_,?_⟩
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLX (by linarith)) (by norm_num)).trans (hVe.symm ▸ H.1)
    · exact (hVe.symm ▸ H.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXL hC.le) (by linarith))
    · simpa only [one_mul] using (div_le_iff₀ (zero_lt_one.trans_le hl)).mp hwl
  have hη : ∀ᶠ n : ℕ in atTop, 1≤T n ∧ T n≤√(y n) ∧ (y n)⁻¹≤((T n)^2)⁻¹ := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hpow : (L n)^8≤y n := pow_le_pow_right₀ hn hκ
    have hT : 1≤T n := one_le_pow₀ hn
    have he : (T n)^2=(L n)^8 := by unfold T; ring
    rw [← he] at hpow
    exact ⟨hT,Real.le_sqrt_of_sq_le hpow,inv_anti₀ (by positivity) hpow⟩
  have hdata : ∀ᶠ n : ℕ in atTop, 1<x n ∧ 2≤y n ∧ 1≤log (y n) ∧
      (1/2:ℝ)≤a n ∧ a n≤1 ∧ 1≤T n ∧ 0≤(y n)⁻¹ ∧ (y n)⁻¹≤((T n)^2)⁻¹ := by
    filter_upwards [hp,hη] with n hn ht
    obtain ⟨hx,hy,hw,ha,hba,_,_,_,_⟩ := hn
    exact ⟨hx,hy,hw,ha,hba.trans hb.le,ht.1,inv_nonneg.mpr (by linarith),ht.2.2⟩
  have hd : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, (log (y n))⁻¹≤|t| → |t|≤T n →
      ‖smoothPerronEuler (y n) (smoothPerronLine (a n) t)‖ ≤
        (y n)⁻¹*friableRealZeta (y n) (a n) := by
    filter_upwards [hp,hη,hY.eventually (smoothPerronEuler_restricted_long hb 1)]
      with n hn ht hD t h₁ h₂
    obtain ⟨_,_,_,ha,hba,_,_,_,_⟩ := hn
    have h := hD _ _ (by linarith) hba h₁ (h₂.trans ht.2.1)
    simpa only [smoothPerronLine,Real.rpow_neg_one,mul_comm] using h
  have hvis : Tendsto (fun n => (√(V n))⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun n => √(V n)) atTop atTop := by
      apply tendsto_sqrt_atTop.comp
      apply tendsto_atTop_mono' atTop _ (hL.const_mul_atTop (show 0<δ/4 by positivity))
      filter_upwards [hp] with n hn
      obtain ⟨_,_,hw,_,_,hl,hv,_,_⟩ := hn
      have h := mul_le_mul_of_nonneg_left hw (show 0≤δ*L n by positivity)
      linarith only [hv,h]
    exact tendsto_inv_atTop_zero.comp htop
  have hR : Tendsto (fun n => W n/√(V n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => √((4/δ)*(W n/L n)))
    · filter_upwards [hp] with n hn
      obtain ⟨_,_,hw,_,_,hl,hv,_,_⟩ := hn
      have hW₀ : 0<W n := zero_lt_one.trans_le hw
      have hL₀ : 0<L n := zero_lt_one.trans_le hl
      have hV₀ : 0<V n := (by positivity : 0<δ*L n*W n/4).trans_le hv
      have hS₀ := sqrt_pos.mpr hV₀
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hW₀.le hS₀.le)]
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,Real.sq_sqrt hV₀.le,div_le_iff₀ hV₀]
      have hF : 0≤(4/δ)*(W n/L n) := by positivity
      calc
        _ = ((4/δ)*(W n/L n))*(δ*L n*W n/4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hv hF
    · simpa only [mul_zero,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (by simpa only [mul_zero] using hWL.const_mul (4/δ))
  have hST : Tendsto (fun n => √(V n)/√(T n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => √C*(L n)⁻¹)
    · filter_upwards [hp] with n hn
      obtain ⟨_,_,_,_,_,hl,_,hv,hwl⟩ := hn
      have hL₀ : 0<L n := zero_lt_one.trans_le hl
      have hS : √(T n)=(L n)^2 := by unfold T; rw [show (L n)^4=((L n)^2)^2 by ring,Real.sqrt_sq (by positivity)]
      have hV : V n≤C*(L n)^2 := by
        calc
          _ ≤ C*L n*W n := hv
          _ ≤ C*L n*L n := mul_le_mul_of_nonneg_left hwl (by positivity)
          _ = _ := by ring
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hS]
      have h := Real.sqrt_le_sqrt hV
      rw [Real.sqrt_mul hC.le,Real.sqrt_sq hL₀.le] at h
      apply (div_le_iff₀ (by positivity : 0<(L n)^2)).mpr
      convert h using 1
      field_simp
    · simpa only [mul_zero] using hInv.const_mul (√C)
  exact friableCountReal_div_saddleMainModel_tendsto (by norm_num) x y T (fun n => (y n)⁻¹)
    hdata hd hvis hR hST

/-- Uniform eventual comparison for the actual count on the entire
comparable-log window. No count asymptotic is a premise. -/
theorem friableCountReal_polylog_comparable {κ : ℕ} (hκ : 8≤κ) {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) : ∀ᶠ n : ℕ in atTop,
    ∀ x : ℝ, (n:ℝ)^δ≤x → x≤n →
      friableCountReal x (saddleCutoff κ n) ≤ 2*friableSaddleMainModel x (saddleCutoff κ n) ∧
      friableSaddleMainModel x (saddleCutoff κ n) ≤ 2*friableCountReal x (saddleCutoff κ n) := by
  classical
  let P (n : ℕ) (x : ℝ) := (n:ℝ)^δ≤x ∧ x≤n
  let Q (n : ℕ) (x : ℝ) :=
    friableCountReal x (saddleCutoff κ n) ≤ 2*friableSaddleMainModel x (saddleCutoff κ n) ∧
    friableSaddleMainModel x (saddleCutoff κ n) ≤ 2*friableCountReal x (saddleCutoff κ n)
  change ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n:ℝ)^δ≤x → x≤n → Q n x
  let x (n : ℕ) := if h : ∃ t, P n t ∧ ¬ Q n t then Classical.choose h else (n:ℝ)
  have hxin : ∀ᶠ n : ℕ in atTop, P n (x n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
    unfold x
    split
    next h => exact (Classical.choose_spec h).1
    next _ => exact ⟨(rpow_le_rpow_of_exponent_le hn₁ hδ₁).trans_eq (rpow_one _),le_rfl⟩
  have H := friableCountReal_polylog_ratio_tendsto hκ hδ x hxin
  filter_upwards [hxin,eventually_ge_atTop (2:ℕ),saddleCutoff_admissible (by omega : 0<κ),
    H.eventually_le_const (show (1:ℝ)<2 by norm_num),
    H.eventually_const_le (show (1/2:ℝ)<1 by norm_num)] with n hxin hn hy hup hlo t ht₁ ht₂
  have hn₁ : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hp := friableSaddleMainModel_pos ((one_lt_rpow hn₁ hδ).trans_le hxin.1) hy.1
  have hup := (div_le_iff₀ hp).mp hup
  have hlo := (le_div_iff₀ hp).mp hlo
  have hQ : Q n (x n) := ⟨hup,by linarith only [hlo]⟩
  by_contra h
  have hex : ∃ t, P n t ∧ ¬ Q n t := ⟨t,⟨ht₁,ht₂⟩,h⟩
  unfold x at hQ
  rw [dite_eq_left hex] at hQ
  exact (Classical.choose_spec hex).2 hQ

end
end Patience.Sharp
