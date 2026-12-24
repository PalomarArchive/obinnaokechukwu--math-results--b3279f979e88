module
public import Patience.ButsonMinorPointCharacterMangoldtTruncation
public import Mathlib.NumberTheory.LSeries.SumCoeff

/-! # Chebyshev majorant for the actual right-line Mangoldt mass

The positive sum in the far part of the book's Perron remainder
is bounded directly by the actual unweighted Chebyshev bound.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set Filter Asymptotics MeasureTheory
open scoped Topology Chebyshev
noncomputable section

/-- Positive Dirichlet mass used in Montgomery–Vaughan 11.16. -/
def smoothMangoldtMass (a : ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)

private theorem smoothMangoldtMass_eq_re_lseries (a : ℝ) (ha : 1<a) :
    smoothMangoldtMass a =
      (LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) (a:ℂ)).re := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s:=(a:ℂ)) (by simpa only [Complex.ofReal_re] using ha)
  unfold LSeriesSummable at hs
  unfold smoothMangoldtMass LSeries
  rw [Complex.re_tsum hs]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  have hn₀ : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn,← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow hn₀.le,← Complex.ofReal_div,Complex.ofReal_re,
    rpow_neg hn₀.le,div_eq_mul_inv]

/-- Exact elementary Chebyshev bound for the genuine positive
von Mangoldt Dirichlet mass at abscissa a>1. -/
theorem smoothMangoldtMass_le {a : ℝ} (ha : 1<a) :
    smoothMangoldtMass a ≤ a*(log 4+4)/(a-1) := by
  let C := log 4+4
  have hC : 0<C := by unfold C; positivity
  have ha₀ : 0<a := by linarith
  have hP (t : ℝ) : (∑ n ∈ Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n)=ψ t := by
    rw [Chebyshev.psi,show Finset.Icc 1 ⌊t⌋₊=Finset.Ioc 0 ⌊t⌋₊ by ext n; simp [Nat.succ_le_iff]]
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k)=O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [] with n
    have hn : (∑ k ∈ Icc 1 n,ArithmeticFunction.vonMangoldt k)=ψ (n:ℝ) := by
      simpa only [Nat.floor_natCast] using hP (n:ℝ)
    rw [hn,rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Chebyshev.psi_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n => ArithmeticFunction.vonMangoldt n)
    (show (0:ℝ)≤1 by norm_num) (s:=(a:ℂ)) (by simpa only [Complex.ofReal_re] using ha) hO
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  let F (t : ℝ) := ψ t*t^(-(a+1))
  have hEq :
      (∫ t in Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k:ℂ)) *
        (t:ℂ)^(-((a:ℂ)+1))) = ((∫ t in Ioi (1:ℝ),F t):ℝ) := by
    have hc : (∫ t in Ioi (1:ℝ), (F t:ℂ)) = ((∫ t in Ioi (1:ℝ),F t):ℝ) :=
      integral_ofReal
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans hc
    intro t ht
    have ht₀ : 0<t := zero_lt_one.trans (mem_Ioi.mp ht)
    dsimp only
    rw [show -((a:ℂ)+1)=((-(a+1):ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht₀.le,← Complex.ofReal_sum,hP,← Complex.ofReal_mul]
  have hRep : smoothMangoldtMass a = a*∫ t in Ioi (1:ℝ),F t := by
    rw [smoothMangoldtMass_eq_re_lseries a ha,hL,hEq,← Complex.ofReal_mul,Complex.ofReal_re]
  have hDom (t : ℝ) (ht : t∈Ioi (1:ℝ)) : F t≤C*t^(-a) := by
    have ht₀ : 0<t := zero_lt_one.trans ht
    unfold F
    refine (mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht₀.le)
      (rpow_nonneg ht₀.le _)).trans_eq ?_
    change C*t*t^(-(a+1)) = C*t^(-a)
    rw [mul_assoc]
    have hT : t*t^(-(a+1))=t^(-a) := by
      calc
        _ = t^(1:ℝ)*t^(-(a+1)) := by rw [rpow_one]
        _ = t^(1+(-(a+1))) := (rpow_add ht₀ _ _).symm
        _ = _ := by congr 1; ring
    rw [hT]
  have hF₀ (t : ℝ) (ht : t∈Ioi (1:ℝ)) : 0≤F t :=
    mul_nonneg (Chebyshev.psi_nonneg _) (rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  have hfMeas : Measurable F := by
    unfold F
    exact Chebyshev.psi_mono.measurable.mul (by fun_prop)
  have hCI : IntegrableOn (fun t : ℝ => C*t^(-a)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -a< -1) (by norm_num : (0:ℝ)<1)).const_mul _
  have hfI : IntegrableOn F (Ioi 1) :=
    hCI.mono' hfMeas.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ t ht)]
      exact hDom t ht)
  rw [hRep]
  calc
    _ ≤ a*(∫ t in Ioi (1:ℝ), C*t^(-a)) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hfI hCI measurableSet_Ioi hDom) ha₀.le
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -a< -1) (by norm_num : (0:ℝ)<1),
        one_rpow]
      change a*(C*(-1/(-a+1))) = a*C/(a-1)
      rw [show -a+1=-(a-1) by ring]
      field_simp

end
end Patience.Sharp
