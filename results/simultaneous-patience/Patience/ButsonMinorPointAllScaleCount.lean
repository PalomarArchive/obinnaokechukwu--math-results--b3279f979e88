module
public import Patience.ButsonMinorPointRankinAbsorb

/-! # Actual smooth-count comparison from restricted comparable-log HT

The two source ranges meet at t=Y^(1/2). Near the anchor the
checked saddle-model comparison uses the variance ratio, while far
below it the true Rankin saving needs no count approximation at t.
Thus actual upper/lower HT comparison is requested only on a
comparable-log window, not at the smallest AP endpoint. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- A uniform smooth-count ratio at every positive t≤Y whose
anchor Y is comparable-log to original N. The explicit remaining
input is the actual restricted HT model comparison. -/
theorem minorTrueSmoothCount_all_scales_of_anchor_model {κ : ℕ} (hκ : 2≤κ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ A B : ℝ, 0≤A → 0≤B →
        (∀ x : ℝ, (N:ℝ)^(ε/2)≤x → x≤N →
          friableCountReal x y≤A*friableSaddleMainModel x y ∧
            friableSaddleMainModel x y≤B*friableCountReal x y) →
        ∀ Y t : ℝ, (N:ℝ)^ε≤Y → Y≤N → 0<t → t≤Y →
          friableCountReal t y ≤
            C*(A+1)*B*friableCountReal Y y*(t/Y)^(smoothSaddle N y) := by
  obtain ⟨D,hD,hvar⟩ := friableSaddleVariance_polylog_range hκ (show 0<ε/2 by positivity)
  obtain ⟨F,hF,hfar⟩ := minorFarRankin_polylog_scale_of_anchor_lower hκ
    (show (1:ℝ)/2<1 by norm_num) hε
  let R := √(8*D/ε)
  have hR : 0<R := sqrt_pos.mpr (by positivity)
  refine ⟨F+R,by positivity,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hvar,hfar,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hv hfar hy hN
  dsimp only at hv hfar ⊢
  intro A B hA hB hmodel Y t hNY hYN ht htY
  let y := saddleCutoff κ N
  let α := smoothSaddle Y y
  let αN := smoothSaddle N y
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hY1 : 1<Y := (one_lt_rpow hN1 hε).trans_le hNY
  have hY0 := zero_lt_one.trans hY1
  have hNY' : (N:ℝ)^(ε/2)≤Y :=
    (rpow_le_rpow_of_exponent_le hN1.le (by linarith)).trans hNY
  have hL0 := log_pos hY1
  have hlogy : 0≤log y := log_nonneg (by linarith [hy.1])
  have hA1 : 1≤A+1 := by linarith
  have hR1 : F≤(F+R)*(A+1) := by
    have hm := mul_le_mul_of_nonneg_left hA1 (by positivity : 0≤F+R)
    nlinarith only [hm,hR.le]
  have hR2 : A*R≤(F+R)*(A+1) := by
    have hm := mul_nonneg hF.le hA
    nlinarith only [hm,hR.le,hF.le]
  have hPY : 0≤friableCountReal Y y := by unfold friableCountReal; positivity
  have hratio : (t/Y)^α≤(t/Y)^αN :=
    rpow_le_rpow_of_exponent_ge (div_pos ht hY0) ((div_le_one hY0).2 htY)
      (smoothSaddle_antitone_first hY1 hYN hy.1)
  change friableCountReal t y ≤ ((F+R)*(A+1)*B)*friableCountReal Y y*(t/Y)^αN
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (show 0≤((F+R)*(A+1)*B)*friableCountReal Y y by positivity))
  have hmY := (hmodel Y hNY' hYN).2
  by_cases hsmall : t≤Y^((1:ℝ)/2)
  · have h := hfar Y t B hNY hYN ht hsmall hB hmY
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR1 hB) hPY) (by positivity))
  · have hlogt0 : (N:ℝ)^(ε/2)≤t := by
      have he : (N:ℝ)^(ε/2)=((N:ℝ)^ε)^((1:ℝ)/2) := by
        rw [← rpow_mul hN0.le]
        congr 1
        ring
      rw [he]
      exact (rpow_le_rpow (rpow_nonneg hN0.le _) hNY (by norm_num)).trans (not_le.mp hsmall).le
    have ht1 : 1<t := (one_lt_rpow hN1 (by positivity : 0<ε/2)).trans_le hlogt0
    have htN := htY.trans hYN
    have hmt := (hmodel t hlogt0 htN).1
    have hlogt : ε/2*log (N:ℝ)≤log t := by
      have h := log_le_log (rpow_pos_of_pos hN0 _) hlogt0
      rwa [log_rpow hN0] at h
    have hlogY := log_le_log hY0 hYN
    have hR2' : R^2=8*D/ε := sq_sqrt (by positivity)
    have hV : friableSaddleVariance y α≤R^2*friableSaddleVariance y (smoothSaddle t y) := by
      refine ((hv Y hNY' hYN).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogY hD.le) hlogy)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv t hlogt0 htN).1 (sq_nonneg R))
      rw [hR2']
      have h := mul_le_mul_of_nonneg_left hlogt (by positivity : 0≤2*D/ε)
      have he : (2*D/ε)*(ε/2*log (N:ℝ))=D*log (N:ℝ) := by field_simp
      rw [he] at h
      have hh := mul_le_mul_of_nonneg_right h hlogy
      convert hh using 1; ring
    have h := friableCountReal_scale_of_counting ht1 htY hy.1 hR.le hA hV hmt hmY
    have h' : friableCountReal t y≤(A*R*B)*friableCountReal Y y*(t/Y)^α := by
      simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR2 hB) hPY)
      (show 0≤(t/Y)^α by positivity))

end
end Patience.Sharp
