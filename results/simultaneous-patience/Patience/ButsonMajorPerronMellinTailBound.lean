module
public import Patience.ButsonMajorPerronMellinLogBound

/-! # The far side of the complex logarithmic-wave split -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

private theorem mellin_primitive_deriv {u : ℝ} (hu : u≠0) (t : ℝ) :
    HasDerivAt (smoothArchPrimitive u) (smoothArchAngular u t) t := by
  let c := Complex.I*(u:ℂ)
  have hc : c≠0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hu)
  have he : HasDerivAt (fun x : ℂ => Complex.exp (c*x)) (Complex.exp (c*t)*c) (t:ℂ) :=
    (Complex.hasDerivAt_exp _).comp _
      (by simpa only [id_eq,mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul c))
  have h := (he.comp_ofReal.sub_const 1).div_const c
  rw [mul_div_cancel_right₀ _ hc] at h
  exact h

/-- Generic exact source far-interval estimate, with both endpoints
and the differentiated weight genuinely controlled. The upper
power is strictly below one, including the original α=1 after
the selectable ε loss. -/
theorem smoothMellin_weighted_tail {h σ u P D : ℝ} {f f' : ℝ → ℂ}
    (hh : 0<h) (hh₁ : h≤1) (hσ : σ<1) (hu : u≠0)
    (hP : 0≤P) (hD : 0≤D)
    (hc : ContinuousOn f (Icc h 1)) (hc' : ContinuousOn f' (Icc h 1))
    (hd : ∀ t∈Icc h 1, HasDerivAt f (f' t) t)
    (hf : ∀ t∈Icc h 1, ‖f t‖ ≤ P*t^(σ-1))
    (hf' : ∀ t∈Icc h 1, ‖f' t‖ ≤ D*t^(σ-2)) :
    ‖∫ t in h..1, f t*smoothArchAngular u t‖ ≤
      (2/|u|)*(2*P+D/(1-σ))*h^(σ-1) := by
  let g := smoothArchPrimitive u
  let B := 2/|u|
  have hB : 0≤B := by unfold B; positivity
  have hg : Continuous g := by unfold g smoothArchPrimitive smoothArchAngular; fun_prop
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=h) (b:=1) (u:=f) (v:=g) (u':=f') (v':=smoothArchAngular u)
    (by rwa [uIcc_of_le hh₁]) hg.continuousOn
    (fun t ht => hd t (by rw [min_eq_left hh₁,max_eq_right hh₁] at ht; exact Ioo_subset_Icc_self ht))
    (fun t _ => mellin_primitive_deriv hu t)
    ((by rwa [uIcc_of_le hh₁] : ContinuousOn f' [[h,1]]).intervalIntegrable)
    ((by unfold smoothArchAngular; fun_prop : Continuous (smoothArchAngular u)).intervalIntegrable _ _)
  have h1 : ‖f 1*g 1‖≤P*B := by
    rw [norm_mul]
    apply mul_le_mul _ (norm_smoothArchPrimitive_le u 1) (norm_nonneg _) hP
    simpa only [one_rpow,mul_one] using hf 1 ⟨hh₁,le_rfl⟩
  have h2 : ‖f h*g h‖≤P*h^(σ-1)*B := by
    rw [norm_mul]
    exact mul_le_mul (hf h ⟨le_rfl,hh₁⟩) (norm_smoothArchPrimitive_le u h)
      (norm_nonneg _) (by positivity)
  have hPow : 1≤h^(σ-1) := one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ (by linarith)
  have hσ₀ : 0<1-σ := sub_pos.mpr hσ
  have hi : ‖∫ t in h..1,f' t*g t‖ ≤ B*(D/(1-σ))*h^(σ-1) := by
    have hcG : ContinuousOn (fun t : ℝ => D*t^(σ-2)*B) [[h,1]] := by
      apply ContinuousOn.mul_const
      apply ContinuousOn.const_mul
      exact continuousOn_id.rpow_const (fun t ht => .inl
        (hh.trans_le ((uIcc_of_le hh₁) ▸ ht).1).ne')
    have hcF : ContinuousOn (fun t => f' t*g t) [[h,1]] := by
      rw [uIcc_of_le hh₁]
      exact hc'.mul hg.continuousOn
    calc
      _ ≤ ∫ t in h..1, ‖f' t*g t‖ := intervalIntegral.norm_integral_le_integral_norm hh₁
      _ ≤ ∫ t in h..1, D*t^(σ-2)*B := by
        apply intervalIntegral.integral_mono_on hh₁ hcF.intervalIntegrable.norm hcG.intervalIntegrable
        intro t ht
        rw [norm_mul]
        exact mul_le_mul (hf' t ht) (norm_smoothArchPrimitive_le u t) (norm_nonneg _)
          (mul_nonneg hD (rpow_nonneg (hh.trans_le ht.1).le _))
      _ = B*(D/(1-σ))*(h^(σ-1)-1) := by
        have hn : (0:ℝ)∉[[h,1]] := by rw [uIcc_of_le hh₁]; exact fun ht => not_le_of_gt hh ht.1
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
          integral_rpow (.inr ⟨by linarith,hn⟩),show σ-2+1=σ-1 by ring,one_rpow]
        have hσ₁ : σ-1≠0 := sub_ne_zero.mpr hσ.ne
        field_simp [hσ₁,hσ₀.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  rw [hI]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hi).trans ?_)
  calc
    _ ≤ P*h^(σ-1)*B+P*h^(σ-1)*B+B*(D/(1-σ))*h^(σ-1) := by
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow hP
    _ = _ := by unfold B; ring

end
end Patience.Sharp
