module
public import Patience.ButsonMajorCenteredArc
public import Patience.ButsonAnalyticMajorGeometry

/-! # Exact wrapping and translation of the §8.1 arcs

Interior reduced centers need no boundary correction. The endpoints at
0/1 and 1/1 are the two halves of one centered integral, by period one
of the actual normalized count integrand. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory
open scoped Interval
noncomputable section

def smoothMajorNormalizedIntegrand (N : ℕ) (y θ : ℝ) : ℂ :=
  smoothCircleChar (-(N:ℝ)*θ)*(smoothMajorNormalizedWave N y θ)^3

private theorem circleChar_add_int (x : ℝ) (k : ℤ) :
    smoothCircleChar (x+k)=smoothCircleChar x := by
  unfold smoothCircleChar
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  have he : Complex.exp (2*(Real.pi:ℂ)*Complex.I*((k:ℝ):ℂ))=1 := by
    rw [Complex.ofReal_intCast, mul_comm _ (k:ℂ),Complex.exp_int_mul_two_pi_mul_I]
  rw [he,mul_one]

theorem smoothMajorNormalizedIntegrand_periodic (N : ℕ) (y : ℝ) :
    Function.Periodic (smoothMajorNormalizedIntegrand N y) 1 := by
  intro θ
  have hwave : smoothCircleWave N y (θ+1) = smoothCircleWave N y θ := by
    unfold smoothCircleWave
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_add,mul_one]
    simpa only [Int.cast_natCast] using circleChar_add_int ((n:ℝ)*θ) (n:ℤ)
  unfold smoothMajorNormalizedIntegrand smoothMajorNormalizedWave
  rw [hwave,mul_add,mul_one]
  congr 1
  simpa only [Int.cast_neg,Int.cast_natCast] using
    circleChar_add_int (-(N:ℝ)*θ) (-(N:ℤ))

theorem smoothSourceArc_centered_interior {N q a : ℕ} {Q : ℝ}
    (hN : 0<N) (_hQ : 0≤Q) (hrad : Q<(N:ℝ)) (ha : 0<a) (haq : a<q) :
    smoothSourceArc N Q a q =
      Icc ((a:ℝ)/q-Q/((q:ℝ)*N)) ((a:ℝ)/q+Q/((q:ℝ)*N)) := by
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.zero_lt_of_lt haq
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
  have haq1 : (a:ℝ)+1≤q := by exact_mod_cast haq
  have hsmall : Q/(N:ℝ)<1 := (div_lt_one hN0).mpr hrad
  have he : Q/((q:ℝ)*N)=(Q/N)/(q:ℝ) := by
    field_simp
  rw [he,← sub_div,← add_div]
  ext θ
  simp only [smoothSourceArc,mem_inter_iff,mem_ofPred_eq,mem_Icc,mem_Ico,abs_le,
    div_le_iff₀ hq,le_div_iff₀ hq]
  constructor
  · rintro ⟨_,hl,hu⟩
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    have hz : (0:ℝ)≤θ := by
      apply nonneg_of_mul_nonneg_right _ hq
      linarith
    have h1 : θ<1 := by
      by_contra! ht
      have H := mul_le_mul_of_nonneg_left ht hq.le
      linarith
    exact ⟨⟨hz,h1⟩,by linarith,by linarith⟩

/-- The actual interior integral translated to the signed offset. -/
theorem smoothMajor_interior_eq_centered {N q a : ℕ} {Q : ℝ} (y : ℝ)
    (hN : 0<N) (hQ : 0≤Q) (hrad : Q<(N:ℝ)) (ha : 0<a) (haq : a<q) :
    (∫ θ in smoothSourceArc N Q a q, smoothMajorNormalizedIntegrand N y θ) =
      ∫ δ in Icc (-Q/((q:ℝ)*N)) (Q/((q:ℝ)*N)),
        smoothMajorNormalizedIntegrand N y ((a:ℝ)/q+δ) := by
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.zero_lt_of_lt haq
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  let R := Q/((q:ℝ)*N)
  let c := (a:ℝ)/q
  have hR : 0≤R := div_nonneg hQ (mul_nonneg hq.le hN0.le)
  have hb : -R≤R := by linarith
  have hc : c-R≤c+R := by linarith
  rw [smoothSourceArc_centered_interior hN hQ hrad ha haq,neg_div]
  change (∫ θ in Icc (c-R) (c+R), smoothMajorNormalizedIntegrand N y θ) =
    ∫ δ in Icc (-R) R, smoothMajorNormalizedIntegrand N y (c+δ)
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (show c+(-R)≤c+R by linarith)]
  rw [sub_eq_add_neg]

private theorem smoothMajor_left_arc {N : ℕ} {Q : ℝ} (hN : 0<N) (hQ : 0≤Q)
    (hQU : Q < (N:ℝ)) : smoothSourceArc N Q 0 1 = Icc 0 (Q/(N:ℝ)) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hR := (div_lt_one hN0).mpr hQU
  have hR0 := div_nonneg hQ hN0.le
  ext θ
  simp only [smoothSourceArc,Nat.cast_one,Nat.cast_zero,one_mul,sub_zero,mem_inter_iff,
    mem_Ico,mem_Icc,mem_ofPred_eq,abs_le]
  constructor <;> intro h
  · exact ⟨h.1.1,h.2.2⟩
  · exact ⟨⟨h.1,h.2.trans_lt hR⟩,by linarith,h.2⟩

private theorem smoothMajor_right_arc {N : ℕ} {Q : ℝ} (hN : 0<N) (hQ : 0≤Q)
    (hQU : Q<(N:ℝ)) : smoothSourceArc N Q 1 1 = Ico (1-Q/(N:ℝ)) 1 := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hR := (div_lt_one hN0).mpr hQU
  have hR0 := div_nonneg hQ hN0.le
  ext θ
  simp only [smoothSourceArc,Nat.cast_one,one_mul,mem_inter_iff,mem_Ico,mem_ofPred_eq,abs_le]
  constructor <;> intro h
  · exact ⟨by linarith [h.2.1],h.1.2⟩
  · exact ⟨⟨by linarith [h.1],h.2⟩,by linarith [h.1],by linarith [h.2]⟩

/-- The two endpoint half-arcs equal one centered q=1 term, not two. -/
theorem smoothMajor_endpoint_eq_centered {N : ℕ} {Q : ℝ} (y : ℝ)
    (hN : 0<N) (hQ : 0≤Q) (hQU : Q<(N:ℝ)) :
    (∫ θ in smoothSourceArc N Q 0 1, smoothMajorNormalizedIntegrand N y θ) +
    (∫ θ in smoothSourceArc N Q 1 1, smoothMajorNormalizedIntegrand N y θ) =
      ∫ δ in Icc (-Q/(N:ℝ)) (Q/(N:ℝ)), smoothMajorNormalizedIntegrand N y δ := by
  let R := Q/(N:ℝ)
  let f := smoothMajorNormalizedIntegrand N y
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hR : 0≤R := div_nonneg hQ hN0.le
  have hper := smoothMajorNormalizedIntegrand_periodic N y
  have hf : Continuous f := by
    have hw := continuous_smoothCircleWave N y
    unfold f smoothMajorNormalizedIntegrand smoothMajorNormalizedWave smoothCircleChar
    fun_prop
  rw [smoothMajor_left_arc hN hQ hQU,smoothMajor_right_arc hN hQ hQU,neg_div]
  change (∫ θ in Icc 0 R, f θ) + (∫ θ in Ico (1-R) 1, f θ) = ∫ θ in Icc (-R) R, f θ
  rw [integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le (show 1-R≤1 by linarith),
    ← intervalIntegral.integral_of_le (show -R≤R by linarith)]
  have hshift : (∫ θ in (1-R:ℝ)..1, f θ) = ∫ θ in (-R:ℝ)..0, f θ := by
    have h := intervalIntegral.integral_comp_add_right (f := f) (a := -R) (b := 0) (1:ℝ)
    rw [zero_add,show -R+1=1-R by ring] at h
    calc
      _ = ∫ θ in (-R:ℝ)..0, f (θ+1) := h.symm
      _ = _ := intervalIntegral.integral_congr (fun θ _ => hper θ)
  rw [hshift,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-R) 0) (hf.intervalIntegrable 0 R)

theorem smoothMajorComplexCoefficient_eq_frequency (N q a : ℕ) [NeZero q] (α y : ℝ) :
    smoothMajorComplexCoefficient N q α y ((a:ℝ)/q) (a:ZMod q) =
      smoothModulusFrequencyTerm q N α y (a:ZMod q) := by
  unfold smoothMajorComplexCoefficient smoothModulusFrequencyTerm
  congr 1
  have harg : (a : ZMod q) * (-(N:ZMod q)) = (-((a:ℤ)*(N:ℤ)) : ℤ) := by push_cast; ring
  rw [harg,ZMod.stdAddChar_coe]
  unfold smoothCircleChar
  congr 1
  push_cast
  ring

/-- The source major normalized integrand is exactly the actual circle
integrand divided by Ψ³ on every frequency. -/
theorem smoothMajorNormalizedIntegrand_eq_div (N : ℕ) (y θ : ℝ) :
    smoothMajorNormalizedIntegrand N y θ =
      smoothCircleIntegrand N y θ / ((friables N y).card : ℂ)^3 := by
  unfold smoothMajorNormalizedIntegrand smoothMajorNormalizedWave smoothCircleIntegrand
  rw [div_pow,mul_div_assoc]


end
end Patience.Sharp
