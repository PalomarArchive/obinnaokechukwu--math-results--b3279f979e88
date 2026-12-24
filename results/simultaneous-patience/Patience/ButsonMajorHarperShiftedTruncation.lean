module
public import Patience.ButsonMajorHarperShiftedPerron
public import Patience.ButsonMajorPerronFormula

/-! # True ordinary Mangoldt truncation at a complex frequency

Harper Appendix A.1, before moving the actual L'/L contour. The
literal y-cutoff with weights Λ(n)χ(n)n^(-iτ) has the same positive
truncation envelope as the unshifted formula because the phase is
unimodular. No quantitative estimate of zero contributions. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section


private def normalTruncCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) (τ : ℝ)
    (n : ℕ) : ℂ :=
  smoothCharacterMangoldtCoeff χ n*smoothPerronGeo n ((τ:ℂ)*Complex.I)

private theorem normalTruncCoeff_zero {m : ℕ} (χ : DirichletCharacter ℂ m) (τ : ℝ) :
    normalTruncCoeff χ τ 0=0 := by simp [normalTruncCoeff,smoothCharacterMangoldtCoeff]

private theorem normalTruncCoeff_norm {m : ℕ} (χ : DirichletCharacter ℂ m)
    (τ : ℝ) (n : ℕ) : ‖normalTruncCoeff χ τ n‖≤ArithmeticFunction.vonMangoldt n := by
  have hΛ : 0≤ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hGeo : ‖smoothPerronGeo n ((τ:ℂ)*Complex.I)‖=1 := by
    simp only [smoothPerronGeo,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,neg_zero,exp_zero]
  unfold normalTruncCoeff smoothCharacterMangoldtCoeff
  rw [norm_mul,norm_mul,hGeo,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hΛ]
  exact mul_le_of_le_one_left hΛ (χ.norm_le_one _)

private theorem normal_trunc_indicator_tsum {m : ℕ} (χ : DirichletCharacter ℂ m)
    (τ : ℝ) {x : ℝ} (hx : 0<x) :
    (∑' n : ℕ, if n≠0 ∧ (n:ℝ)≤x then normalTruncCoeff χ τ n else 0) =
      smoothCharacterMangoldtMoment x χ ((τ:ℂ)*Complex.I) := by
  let f (n : ℕ) := if n≠0 ∧ (n:ℝ)≤x then normalTruncCoeff χ τ n else 0
  have hout (n : ℕ) (hn : n∉Ioc 0 ⌊x⌋₊) : f n=0 := by
    apply ite_eq_right
    intro h
    exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h.1,Nat.le_floor h.2⟩)
  change (∑' n, f n)=_
  rw [tsum_eq_sum hout]
  unfold smoothCharacterMangoldtMoment
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_Ioc.mp hn
  rw [show f n=normalTruncCoeff χ τ n from
    ite_eq_left ⟨hn'.1.ne',(Nat.le_floor_iff hx.le).mp hn'.2⟩]
  unfold normalTruncCoeff smoothCharacterMangoldtCoeff
  ring

private theorem normal_mangoldt_scalar_majorant {a : ℝ} (ha : 1<a) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (a:ℂ)) (by simpa only [Complex.ofReal_re] using ha)
  unfold LSeriesSummable at hs
  apply hs.norm.congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<n by exact_mod_cast Nat.pos_of_ne_zero hn),
    Complex.ofReal_re,rpow_neg (by positivity),div_eq_mul_inv]

/-- Actual shifted character Mangoldt Perron formula before the contour
shift: no approximation to the frequency or cutoff is made. -/
theorem smoothHarperShiftedMangoldtContour_count_error {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (τ : ℝ) {x a T : ℝ} (hx : 0<x) (ha : 1<a) (hT : 0<T) :
    ‖smoothHarperShiftedMangoldtContour x a T τ χ-
      smoothCharacterMangoldtMoment x χ ((τ:ℂ)*Complex.I)‖ ≤
      2*x^a*∑' n : ℕ, (ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a))*
        smoothPerronErrorWeight T (x/(n:ℝ)) := by
  let z (n : ℕ) := x/(n:ℝ)
  let A := normalTruncCoeff χ τ
  let F (n : ℕ) := A n*smoothPerronScalar a T (z n)
  let G (n : ℕ) := if n≠0 ∧ (n:ℝ)≤x then A n else 0
  let f (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)
  let W (n : ℕ) := f n*smoothPerronErrorWeight T (z n)
  have ha₀ : 0<a := by linarith
  have hN (n : ℕ) : 0≤ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hf₀ (n : ℕ) : 0≤f n := mul_nonneg (hN n) (rpow_nonneg (by positivity) _)
  have hW : Summable W := (normal_mangoldt_scalar_majorant ha).of_nonneg_of_le (fun n =>
    mul_nonneg (hf₀ n) (by
      unfold smoothPerronErrorWeight
      split_ifs <;> positivity)) (fun n =>
    mul_le_of_le_one_right (hf₀ n) (by
      unfold smoothPerronErrorWeight
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _))
  have hFG (n : ℕ) : ‖F n-G n‖≤(2*x^a)*W n := by
    by_cases hn : n=0
    · simp [hn,F,G,A,W,f,normalTruncCoeff_zero]
    have hn₀ : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hz : 0<z n := div_pos hx hn₀
    have he : 1≤z n ↔ (n:ℝ)≤x := by
      unfold z
      rw [le_div_iff₀ hn₀,one_mul]
    have hp : (z n)^a=x^a*(n:ℝ)^(-a) := by
      unfold z
      rw [div_rpow hx.le hn₀.le,rpow_neg hn₀.le,div_eq_mul_inv]
    have h := smoothPerronScalar_error_inclusive hz ha₀ hT
    change ‖smoothPerronScalar a T (z n) - (if 1≤z n then (1:ℂ) else 0)‖ ≤
      2*(z n)^a*smoothPerronErrorWeight T (z n) at h
    simp only [he,hp] at h
    have hTerm : F n-G n=A n*(smoothPerronScalar a T (z n) -
        if (n:ℝ)≤x then 1 else 0) := by
      unfold F G
      rw [mul_sub,mul_ite,mul_one,mul_zero]
      simp only [hn,ne_eq,not_false_eq_true,true_and]
    have hA : ‖A n‖≤ArithmeticFunction.vonMangoldt n :=
      normalTruncCoeff_norm χ τ n
    rw [hTerm,norm_mul]
    refine (mul_le_mul hA h (norm_nonneg _) (hN n)).trans_eq ?_
    unfold W f
    ring
  have hSumFG : Summable (fun n => ‖F n-G n‖) :=
    (hW.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hFG
  have hG : Summable G := by
    apply summable_of_ne_finset_zero (s:=Icc 0 ⌊x⌋₊)
    intro n hn
    apply ite_eq_right
    intro h
    exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor h.2⟩)
  have hF : Summable F := by
    have h := hSumFG.of_norm.add hG
    simpa only [sub_add_cancel] using h
  rw [smoothHarperShiftedMangoldtContour_eq_tsum χ hx ha T τ,← normal_trunc_indicator_tsum χ τ hx]
  change ‖(∑' n,F n)-(∑' n,G n)‖≤(2*x^a)*∑' n,W n
  rw [← hF.tsum_sub hG]
  calc
    _ ≤ ∑' n,‖F n-G n‖ := norm_tsum_le_tsum_norm hSumFG
    _ ≤ ∑' n,(2*x^a)*W n := hSumFG.tsum_le_tsum hFG (hW.mul_left _)
    _ = _ := hW.tsum_mul_left _

end
end Patience.Sharp
