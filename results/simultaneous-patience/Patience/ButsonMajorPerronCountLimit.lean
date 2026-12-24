module
public import Patience.ButsonMajorPerronCoreLimit
public import Patience.ButsonMajorPerronCentralCount
public import Patience.ButsonMinorPointScalingModel
public import Patience.ButsonMinorPointVarianceBridge

/-! # Transfer of the central saddle limit to the literal friable count -/

@[expose] public section
namespace Patience.Sharp
open Real Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The actual count divided by the HT saddle main term tends to one
once the genuine contour error vanishes on the Gaussian scale. -/
theorem friableCountReal_div_saddleMainModel_tendsto {b : ℝ} (hb : 0<b)
    (x y T η : ℕ → ℝ)
    (hdata : ∀ᶠ n in atTop, 1<x n ∧ 2≤y n ∧ 1≤log (y n) ∧
      b≤smoothSaddle (x n) (y n) ∧ smoothSaddle (x n) (y n)≤1 ∧
      1≤T n ∧ 0≤η n ∧ η n≤((T n)^2)⁻¹)
    (hD : ∀ᶠ n in atTop, ∀ t : ℝ, (log (y n))⁻¹≤|t| → |t|≤T n →
      ‖smoothPerronEuler (y n) (smoothPerronLine (smoothSaddle (x n) (y n)) t)‖ ≤
        η n*friableRealZeta (y n) (smoothSaddle (x n) (y n)))
    (hσ : Tendsto (fun n => (√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))⁻¹)
      atTop (𝓝 0))
    (hR : Tendsto (fun n => log (y n)/√(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n))))
      atTop (𝓝 0))
    (hT : Tendsto (fun n => √(smoothPerronRealVariance (y n) (smoothSaddle (x n) (y n)))/
      √(T n)) atTop (𝓝 0)) :
    Tendsto (fun n => friableCountReal (x n) (y n)/friableSaddleMainModel (x n) (y n))
      atTop (𝓝 1) := by
  let a (n : ℕ) := smoothSaddle (x n) (y n)
  let V (n : ℕ) := smoothPerronRealVariance (y n) (a n)
  let A (n : ℕ) := (x n)^(a n)*friableRealZeta (y n) (a n)
  let D (n : ℕ) := √(V n)*2*π*a n/A n
  let F (n : ℕ) := smoothPerronContour (x n) (y n) (a n) (log (y n))⁻¹
  let Ψ (n : ℕ) := friableCountReal (x n) (y n)
  let s := √(2*π)
  have hs : 0<s := by unfold s; positivity
  have hd : ∀ᶠ n in atTop, 1<x n ∧ 2≤y n ∧ b≤a n ∧ 0<V n := by
    filter_upwards [hdata] with n hn
    refine ⟨hn.1,hn.2.1,hn.2.2.2.1,?_⟩
    unfold V
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact friableSaddleVariance_pos hn.2.1 (hb.trans_le hn.2.2.2.1)
  have hL : Tendsto (fun n => (D n:ℂ)*F n) atTop (𝓝 (s:ℂ)) := by
    apply Tendsto.congr' _ (smoothPerronCentralStandardized_tendsto hb x y hd hσ hR)
    filter_upwards [hd] with n hn
    have H := smoothPerronCentralStandardized_integral (hb.trans_le hn.2.2.1) hn.2.1 hn.2.2.2
    dsimp only at H
    rw [mul_comm (smoothSaddle (x n) (y n)) (log (x n)),
      ← rpow_def_of_pos (zero_lt_one.trans hn.1),← Complex.ofReal_div] at H
    exact H
  obtain ⟨C,hC,hError⟩ := smoothPerronContour_short_count_error hb
  have herrlim : Tendsto (fun n => (D n:ℂ)*(Ψ n)-((D n:ℂ)*F n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => (C*2*π)*(√(V n)/√(T n)))
    · filter_upwards [hdata,hD] with n hn hdn
      obtain ⟨hx,hy,hly,ha,ha₁,hT₁,hη,hη₂⟩ := hn
      have ha₀ : 0<a n := hb.trans_le ha
      have hA : 0<A n := mul_pos (rpow_pos_of_pos (zero_lt_one.trans hx) _) (friableRealZeta_pos _ ha₀)
      have hD₀ : 0≤D n := by unfold D; positivity
      have h := hError (x n) (y n) (a n) (T n) (η n) (zero_lt_one.trans hx) hy
        hly ha ha₁ hT₁ hη hη₂ hdn
      have hr : 0<√(T n) := sqrt_pos.mpr (zero_lt_one.trans_le hT₁)
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD₀,norm_sub_rev]
      refine (mul_le_mul_of_nonneg_left h hD₀).trans ?_
      change D n*(C*A n/√(T n))≤_
      calc
        _ = ((C*2*π)*(√(V n)/√(T n)))*a n := by unfold D; field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ha₁
    · simpa only [mul_zero] using hT.const_mul (C*2*π)
  have hcount : Tendsto (fun n => (D n:ℂ)*(Ψ n)) atTop (𝓝 (s:ℂ)) := by
    simpa only [sub_add_cancel,zero_add] using herrlim.add hL
  have hreal : Tendsto (fun n => D n*Ψ n) atTop (𝓝 s) := by
    simpa only [Function.comp_def,← Complex.ofReal_mul,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (s:ℂ)).comp hcount
  have hr : Tendsto (fun n => D n*Ψ n/s) atTop (𝓝 1) := by
    simpa only [div_self hs.ne'] using hreal.div_const s
  apply Tendsto.congr' _ hr
  filter_upwards [hd] with n hn
  have ha : 0<a n := hb.trans_le hn.2.2.1
  have hA : 0<A n := mul_pos (rpow_pos_of_pos (zero_lt_one.trans hn.1) _) (friableRealZeta_pos _ ha)
  unfold friableSaddleMainModel
  change D n*Ψ n/s = Ψ n/(A n/(a n*√(2*π*friableSaddleVariance (y n) (a n))))
  rw [← smoothPerronRealVariance_eq_friableSaddleVariance, Real.sqrt_mul (by positivity : 0≤2*π)]
  change D n*Ψ n/s=Ψ n/(A n/(a n*(s*√(V n))))
  unfold D
  rw [div_div_eq_mul_div]
  field_simp
  have hss : s^2=2*π := Real.sq_sqrt (by positivity)
  rw [hss]; ring

end
end Patience.Sharp
