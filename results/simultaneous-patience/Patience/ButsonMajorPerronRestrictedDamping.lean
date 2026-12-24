module
public import Patience.ButsonMajorPerronGoodPrime

/-! # Long-frequency damping sufficient for fixed polylogarithms

This is intentionally narrower than HT Lemma 8(ii): a is bounded
away from 1 and the heights are at most sqrt(y). It avoids needing
the source's general complex-frequency prime number theorem. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Uniform beyond the Gaussian central range, for arbitrary desired
power saving in y and any fixed real-part cutoff strictly below one. -/
theorem smoothPerronEuler_restricted_long {b : ℝ} (hb : b<1) (M : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ a τ : ℝ, 0<a → a≤b → (log y)⁻¹≤|τ| → |τ|≤√y →
      ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤ friableRealZeta y a*y^(-M) := by
  obtain ⟨c,hc,hmass⟩ := smoothPerronPrimeCosineMass_restricted
  let B := max 1 M
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  have hM : M≤B := le_max_right _ _
  have h8 := (isLittleO_log_rpow_rpow_atTop (8:ℝ) (show 0<1-b by linarith)).bound
    (c:=c/(4*B)) (by positivity)
  filter_upwards [hmass,h8,tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (2:ℝ)]
    with y hy hl hlog hy₂ a τ ha hab ht hT
  have hy₀ : 0<y := by linarith
  have hL : 0<log y := zero_lt_one.trans_le hlog
  have h8' : (log y)^(8:ℝ)≤c/(4*B)*y^(1-b) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg hL.le 8),abs_of_nonneg (rpow_nonneg hy₀.le _)] at hl
    exact hl
  have hL8 : (log y)^8 ≤ (c/(4*B))*y^(1-b) := by
    rw [← rpow_natCast (log y) 8]
    exact h8'
  have hAmp : 4*M*log y ≤ c*y^(1-a)/(log y)^7 := by
    apply (le_div_iff₀ (pow_pos hL 7)).mpr
    calc
      _ ≤ 4*B*(log y)^8 := by
        rw [pow_succ']
        have hP := mul_le_mul_of_nonneg_right hM (pow_nonneg hL.le 8)
        nlinarith only [hP, pow_succ' (log y) 7]
      _ ≤ c*y^(1-b) := by
        have hbb : 4*B≠0 := by positivity
        have HH := mul_le_mul_of_nonneg_left hL8 (by positivity : 0≤4*B)
        rwa [← mul_assoc, mul_div_cancel₀ _ hbb] at HH
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hc.le
  have hm := hy a τ ha ht hT
  refine (smoothPerronEuler_cosine_damping ha y τ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (friableRealZeta_pos y ha).le
  rw [rpow_def_of_pos hy₀, exp_le_exp]
  linarith only [hm,hAmp,show log y*(-M) = -(M*log y) by ring]

/-- Parameter feasibility for the actual polylog cutoffs. When κ≥2B,
the Perron height log(x)^B and the Lemma 9 Gaussian intermediate
height (sqrt(T))² both lie inside the proved restricted range. -/
theorem smoothPerron_restricted_polylog_heights {κ B : ℕ} (hκ : 0<κ) (hB : 0<B)
    (hκB : 2*B≤κ) (M : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      let y := saddleCutoff κ x
      let a := smoothSaddle x y
      let T := saddleCutoff B x
      1≤T ∧ T≤√y ∧ ∀ τ : ℝ, (log y)⁻¹≤|τ| → |τ|≤T →
        ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤ friableRealZeta y a*y^(-M) := by
  let L := 1-1/(κ:ℝ)
  let b := (1+L)/2
  have hκ₀ : (0:ℝ)<κ := by exact_mod_cast hκ
  have hd : 0<1/(κ:ℝ) := by positivity
  have hL : 0≤L := by
    have hk1 : (1:ℝ)≤κ := by exact_mod_cast hκ
    dsimp [L]
    linarith [(div_le_one hκ₀).mpr hk1]
  have hb : b<1 := by dsimp [b,L]; linarith
  have hb₀ : 0<b := by dsimp [b]; linarith
  have hLb : 1-1/(κ:ℝ)<b := by dsimp [b,L]; linarith
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    exact (tendsto_pow_atTop hκ.ne').comp hlog
  filter_upwards [hy.eventually (smoothPerronEuler_restricted_long hb M),
    smoothSaddle_eventually_upper_test hκ hb₀ hb hLb,smoothSaddle_polylog_spec hκ,
    saddleCutoff_admissible hB,hlog.eventually_ge_atTop 1]
    with n hζ hupper hspec hTall hL₁
  dsimp only
  have hT : saddleCutoff B n≤√(saddleCutoff κ n) := by
    apply Real.le_sqrt_of_sq_le
    unfold saddleCutoff
    rw [← pow_mul,mul_comm B]
    exact pow_le_pow_right₀ hL₁ hκB
  refine ⟨(by linarith [hTall.1]),hT,fun τ ht htt => ?_⟩
  exact hζ _ τ hspec.1 hupper ht (htt.trans hT)

end
end Patience.Sharp
