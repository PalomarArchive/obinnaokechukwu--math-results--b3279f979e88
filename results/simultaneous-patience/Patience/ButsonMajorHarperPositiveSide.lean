module
public import Patience.ButsonMajorHarperPositiveContour
public import Patience.ButsonMajorHarperShiftedRightError
public import Patience.ButsonMajorHarperSeparatedLogDeriv

/-! # Exact quantitative error assembly for the short positive shift

Only actual logarithmic-derivative bounds on the two chosen sides
are consumed. The right truncation is already proved, and the zero
sum is the exact true sum of residues, not an assumed formula. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set MeasureTheory Finset
open scoped Interval
noncomputable section

private def harperSideF {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (x τ : ℝ) (s : ℂ) : ℂ :=
  exp (s*(Real.log x:ℂ))*smoothCharacterMangoldtLogDerivative χ (s+(τ:ℂ)*I)/s

private theorem harperSide_exp_norm {x σ t : ℝ} (hx : 0<x) :
    ‖Complex.exp (((σ:ℂ)+(t:ℂ)*I)*(Real.log x:ℂ))‖=x^σ := by
  rw [Complex.norm_exp,Real.rpow_def_of_pos hx]
  congr 1
  simp [Complex.mul_re,mul_comm]

private theorem harperSide_horizontal_le {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x τ l a v B : ℝ} (hx : 1≤x) (ha : l≤a) (hv : 0<abs v)
    (hB : 0≤B)
    (hF : ∀ σ∈Set.Icc l a,
      ‖logDeriv χ.LFunction ((σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I)‖≤B) :
    ‖∫ s in l..a, harperSideF χ x τ ((s:ℂ)+(v:ℂ)*I)‖≤(x^a*B/abs v)*(a-l) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=x^a*B/abs v) ?_).trans_eq ?_
  · intro σ hσ
    rw [uIoc_of_le ha] at hσ
    let z : ℂ := (σ:ℂ)+(v:ℂ)*I
    have hden : abs v≤‖z‖ := by
      simpa [z,Complex.mul_im] using Complex.abs_im_le_norm z
    have h := hF σ (Ioc_subset_Icc_self hσ)
    have hpow : x^σ≤x^a := rpow_le_rpow_of_exponent_le hx hσ.2
    unfold harperSideF
    rw [norm_div,norm_mul,harperSide_exp_norm (zero_lt_one.trans_le hx),
      smoothCharacterMangoldtLogDerivative,neg_div,norm_neg,← logDeriv_apply]
    exact div_le_div₀ (by positivity) (mul_le_mul hpow h (norm_nonneg _) (by positivity)) hv hden
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]

private theorem harperSide_vertical_le {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x τ l H B : ℝ} (hx : 0<x) (hl : 0<l) (hH : 0<H) (hB : 0≤B)
    (hF : ∀ t∈Set.Icc (-H) H,
      ‖logDeriv χ.LFunction ((l:ℂ)+(t:ℂ)*I+(τ:ℂ)*I)‖≤B) :
    ‖∫ t in -H..H, harperSideF χ x τ ((l:ℂ)+(t:ℂ)*I)‖≤(x^l*B/l)*(2*H) := by
  have hTT : -H≤H := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=x^l*B/l) ?_).trans_eq ?_
  · intro t ht
    rw [uIoc_of_le hTT] at ht
    let z : ℂ := (l:ℂ)+(t:ℂ)*I
    have hden : l≤‖z‖ := by
      simpa [z,Complex.add_re,Complex.mul_re] using Complex.re_le_norm z
    unfold harperSideF
    rw [norm_div,norm_mul,harperSide_exp_norm hx,
      smoothCharacterMangoldtLogDerivative,neg_div,norm_neg,← logDeriv_apply]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hF t (Ioc_subset_Icc_self ht)) (by positivity)) hl hden
  · rw [abs_of_nonneg (by linarith)]
    ring

/-- True positive-contour Mangoldt formula with explicit right truncation
and the actual two horizontal and one vertical error bounds. -/
theorem smoothHarperPositive_formula_error {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (τ : ℝ)
    {x l a H Bₕ Bₗ : ℝ} (hx : 1≤x) (hl : 0<l) (hla : l<a) (ha : 1<a) (ha' : a≤2)
    (hH : 0<H) (hBh : 0≤Bₕ) (hBl : 0≤Bₗ)
    (hBoundary : ∀ w : ℂ, w.re∈Set.Icc l a → w.im∈Set.Icc (-H) H →
      χ.LFunction (w+(τ:ℂ)*I)=0 →
      w.re∈Set.Ioo l a ∧ w.im∈Set.Ioo (-H) H)
    (hHoriz : ∀ v : ℝ, abs v=H → ∀ σ∈Set.Icc l a,
      ‖logDeriv χ.LFunction ((σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I)‖≤Bₕ)
    (hVert : ∀ t∈Set.Icc (-H) H,
      ‖logDeriv χ.LFunction ((l:ℂ)+(t:ℂ)*I+(τ:ℂ)*I)‖≤Bₗ) :
    ∃ S : Finset ℂ,
      (∀ z, z∈S ↔ z.re∈Set.Icc l a ∧ z.im∈Set.Icc (-H) H ∧
        χ.LFunction (z+(τ:ℂ)*I)=0) ∧
      ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-
        ∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
          exp (w*(Real.log x:ℂ))/w)‖≤
        (2*x^a*(H*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
          (8*Real.log (2*x))*(2+2*(2*x/H)*(1+Real.log (2*x))))+
        ((x^l*Bₗ/l)*(2*H)+2*(x^a*Bₕ/H)*(a-l))/(2*Real.pi) := by
  obtain ⟨S,hS,hEq⟩ :=
    smoothHarperShiftedMangoldt_positive_contour_zero_sum χ hχ x hl hla hH hBoundary
  let F := harperSideF χ x τ
  let Z := ∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
    exp (w*(Real.log x:ℂ))/w)
  let V (a : ℝ) := ∫ t in -H..H, F ((a:ℂ)+(t:ℂ)*I)
  let E (v : ℝ) := ∫ s in l..a, F ((s:ℂ)+(v:ℂ)*I)
  let K : ℂ := (2:ℂ)*(Real.pi:ℂ)
  have hK : K≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hEq' : E (-H)-E H+I*V a-I*V l = K*I*Z := hEq
  have hRR : smoothHarperShiftedMangoldtContour x a H τ χ = K⁻¹*V a := by
    unfold smoothHarperShiftedMangoldtContour
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith)]
    rfl
  have hResid : smoothHarperShiftedMangoldtContour x a H τ χ-Z =
      (V l+(E H-E (-H))/I)/K := by
    rw [hRR]
    have hIa : I*(V a-K*Z)=I*V l+(E H-E (-H)) := by linear_combination hEq'
    have hEl : V a-K*Z=V l+(E H-E (-H))/I := by
      apply (mul_right_inj' Complex.I_ne_zero).mp
      rw [hIa]
      field_simp
    rw [← hEl]
    field_simp
  have hE (v : ℝ) (hv : abs v=H) : ‖E v‖≤(x^a*Bₕ/H)*(a-l) := by
    have hv₀ : 0<abs v := by rwa [hv]
    have h := harperSide_horizontal_le χ hx hla.le hv₀ hBh (hHoriz v hv)
    rwa [hv] at h
  have hV := harperSide_vertical_le χ (zero_lt_one.trans_le hx) hl hH hBl hVert
  have hKnorm : ‖K‖=2*Real.pi := by
    unfold K
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  have hSide : ‖smoothHarperShiftedMangoldtContour x a H τ χ-Z‖≤
      ((x^l*Bₗ/l)*(2*H)+2*(x^a*Bₕ/H)*(a-l))/(2*Real.pi) := by
    rw [hResid,norm_div,hKnorm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (norm_add_le _ _).trans (add_le_add hV ?_)
    rw [norm_div,norm_I,div_one]
    have h₁ := hE H (abs_of_pos hH)
    have h₂ := hE (-H) (by rw [abs_neg,abs_of_pos hH])
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])
  refine ⟨S,hS,?_⟩
  change ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-Z‖≤_
  calc
    _ = ‖(smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-
      smoothHarperShiftedMangoldtContour x a H τ χ)+
       (smoothHarperShiftedMangoldtContour x a H τ χ-Z)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      (by rw [norm_sub_rev]; exact smoothHarperShiftedMangoldtContour_quantitative_error χ τ hx ha ha' hH)
      hSide)

end
end Patience.Sharp
