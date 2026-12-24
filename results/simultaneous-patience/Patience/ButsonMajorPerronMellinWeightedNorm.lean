module
public import Patience.ButsonMajorPerronFullWaveError
public import Patience.ButsonMajorPerronMellinOscillation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Actual source height-zero wave upper bound from weighted Mellin damping -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section

/-- Uniform true complex multiplier bound, with first and second
complex derivatives satisfying the same oscillatory envelope. -/
theorem smoothMellinWave_oscillatory_two_derivatives {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ ell z, b≤z.re → z.re≤1 → |z.im|≤1 →
      ‖smoothMellinWave ell z‖≤C*(1+|ell|)^(ε-z.re) ∧
      ‖smoothMellinMoment ell 0 z+z*smoothMellinMoment ell 1 z‖≤C*(1+|ell|)^(ε-z.re) ∧
      ‖2*smoothMellinMoment ell 1 z+z*smoothMellinMoment ell 2 z‖≤C*(1+|ell|)^(ε-z.re) := by
  obtain ⟨C₀,hC₀,H₀⟩ := smoothMellinMoment_oscillatory hε hb (by norm_num : (0:ℝ)≤2) 0
  obtain ⟨C₁,hC₁,H₁⟩ := smoothMellinMoment_oscillatory hε hb (by norm_num : (0:ℝ)≤2) 1
  obtain ⟨C₂,hC₂,H₂⟩ := smoothMellinMoment_oscillatory hε hb (by norm_num : (0:ℝ)≤2) 2
  let C := 2*(C₀+C₁+C₂)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ell z hz₂ hz₃ hz₄
  have hz : 0<z.re := hε.trans (hb.trans_le hz₂)
  have h1 : ‖z‖≤2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at h
    linarith
  have h2 : ‖z-1‖≤2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z-1)
    rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hz₃)] at h
    linarith
  let Q := (1+|ell|)^(ε-z.re)
  have hQ : 0≤Q := rpow_nonneg (by positivity) _
  have H0 := H₀ ell z hz₂ hz₃ h2
  have H1 := H₁ ell z hz₂ hz₃ h2
  have H2 := H₂ ell z hz₂ hz₃ h2
  have hZ (j : ℕ) (K : ℝ) (hK : 0≤K) (h : ‖smoothMellinMoment ell j z‖≤K*Q) :
      ‖z*smoothMellinMoment ell j z‖≤2*K*Q := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul h1 h (norm_nonneg _) (by positivity)
  have hA := hZ 0 C₀ hC₀.le H0
  have hB := (norm_add_le _ _).trans (add_le_add H0 (hZ 1 C₁ hC₁.le H1))
  have hD := (norm_add_le _ _).trans (add_le_add
    (show ‖(2:ℂ)*smoothMellinMoment ell 1 z‖≤2*C₁*Q by
      rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,mul_assoc]
      exact mul_le_mul_of_nonneg_left H1 (by positivity))
    (hZ 2 C₂ hC₂.le H2))
  rw [← smoothMellinWave_eq_moment_zero] at hA
  refine ⟨hA.trans ?_,hB.trans ?_,hD.trans ?_⟩ <;>
    unfold C <;> nlinarith [mul_nonneg hC₀.le hQ,mul_nonneg hC₁.le hQ,mul_nonneg hC₂.le hQ]

/-- Genuine short full weighted contour bound by the exact positive
HT saddle main model times the source frequency envelope. -/
theorem smoothPerronFullWeightedContour_norm_le {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ (x y δ : ℝ), 1<x → 2≤y → 1≤log y →
      b≤smoothSaddle x y → smoothSaddle x y≤1 →
      ‖smoothPerronFullWeightedContour x y (smoothSaddle x y) (log y)⁻¹ δ‖ ≤
        C*friableSaddleMainModel x y*(1+|δ*x|)^(ε-smoothSaddle x y) := by
  have hb₀ : 0<b := hε.trans hb
  obtain ⟨K,hK,hM⟩ := smoothMellinWave_oscillatory_two_derivatives hε hb
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  have hc : 0<c := by unfold c; positivity
  let C := K/√(2*c)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x y δ hx hy hly hb₁ ha₁
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let H := (log y)⁻¹
  let Q := (1+|δ*x|)^(ε-a)
  let A := x^a*friableRealZeta y a
  let G (v : ℝ) := exp (-(c*V)*v^2)
  let z := smoothPerronLine a
  let f (v : ℝ) := smoothPerronEuler y (z v)*
    (weightedPower x (z v)/(z v))*smoothMellinWave (δ*x) (z v)
  have ha : 0<a := hb₀.trans_le hb₁
  have hV : 0<V := by
    unfold V
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact friableSaddleVariance_pos hy ha
  have hH : 0<H := inv_pos.mpr (zero_lt_one.trans_le hly)
  have hA : 0<A := mul_pos (rpow_pos_of_pos (zero_lt_one.trans hx) a) (friableRealZeta_pos y ha)
  have hQ : 0<Q := by unfold Q; positivity
  have hgauss : Integrable G := integrable_exp_neg_mul_sq (mul_pos hc hV)
  have hgauss₀ (v : ℝ) : 0≤G v := (exp_pos _).le
  have hR (v : ℝ) : (z v).re=a := by simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hI (v : ℝ) : (z v).im=v := by simp [z,smoothPerronLine,Complex.add_im,Complex.mul_im]
  have hdamp (v : ℝ) (hv : v∈Ioc (-H) H) : ‖f v‖≤K*(A/a)*Q*G v := by
    have hHv : |v|≤H := abs_le.mpr ⟨hv.1.le,hv.2⟩
    have hH₁ : H≤1 := (inv_le_one₀ (zero_lt_one.trans_le hly)).mpr hly
    have hh : |v| * log y≤1 := by
      calc
        _ ≤ H*log y := mul_le_mul_of_nonneg_right hHv (by linarith)
        _ = _ := inv_mul_cancel₀ (by linarith : log y≠0)
    have hvQ := (hM (δ*x) (z v) (by rwa [hR]) (by rwa [hR])
      (by rw [hI]; exact hHv.trans hH₁)).1
    rw [hR] at hvQ
    have hvE := smoothPerronEuler_central_damping hb₀ hb₁ hy hh
    have hvE' : ‖smoothPerronEuler y (z v)‖≤friableRealZeta y a*G v := by
      refine hvE.trans_eq ?_
      unfold G
      congr 2
      ring
    have hz₂ : a≤‖z v‖ := (le_of_eq (hR v).symm).trans (Complex.re_le_norm _)
    have hp : ‖weightedPower x (z v)/(z v)‖≤x^a/a := by
      rw [norm_div,weightedPower_norm (zero_lt_one.trans hx),hR]
      exact div_le_div_of_nonneg_left (rpow_nonneg (zero_lt_one.trans hx).le _) ha hz₂
    unfold f
    rw [norm_mul,norm_mul]
    have hZ : 0≤friableRealZeta y a*G v := mul_nonneg (friableRealZeta_pos y ha).le (hgauss₀ v)
    have hP : 0≤x^a/a := div_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _) ha.le
    refine (mul_le_mul (mul_le_mul hvE' hp (norm_nonneg _) hZ) hvQ
      (norm_nonneg _) (mul_nonneg hZ hP)).trans_eq ?_
    unfold A
    ring
  have hNorm : ‖∫ v in -H..H,f v‖≤ K*(A/a)*Q*√(π/(c*V)) := by
    have hH₂ : -H≤H := by linarith
    have hint : IntervalIntegrable (fun v => K*(A/a)*Q*G v) volume (-H) H :=
      (hgauss.const_mul _).intervalIntegrable
    calc
      _ ≤ ∫ v in -H..H,K*(A/a)*Q*G v :=
        intervalIntegral.norm_integral_le_of_norm_le hH₂ (Filter.Eventually.of_forall hdamp) hint
      _ ≤ K*(A/a)*Q*(∫ v : ℝ,G v) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hH₂]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hgauss
          (Filter.Eventually.of_forall hgauss₀)) (by positivity)
      _ = _ := by unfold G; rw [integral_gaussian]
  unfold smoothPerronFullWeightedContour
  change ‖(2*(π:ℂ))⁻¹*(∫ v in -H..H,f v)‖ ≤ C*friableSaddleMainModel x y*Q
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    show ‖(2:ℂ)‖=2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq ?_
  unfold friableSaddleMainModel C
  change _ = (K/√(2*c))*(A/(a*√(2*π*friableSaddleVariance y a)))*Q
  rw [← smoothPerronRealVariance_eq_friableSaddleVariance]
  change _ = (K/√(2*c))*(A/(a*√(2*π*V)))*Q
  rw [show 2*π*V=2*(π*V) by ring]
  simp only [Real.sqrt_div pi_pos.le,Real.sqrt_mul hc.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
    Real.sqrt_mul pi_pos.le]
  field_simp
  have h2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hpi : (√π)^2=π := Real.sq_sqrt pi_pos.le
  rw [h2,hpi]
  ring

end
end Patience.Sharp
