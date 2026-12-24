module
public import Patience.ButsonMinorPointTZSieveMobius
public import Patience.ButsonMinorPointTZSieveHarmonic
import Mathlib.Tactic

/-! The optimized one-dimensional Selberg coefficients and actual
log-saving rough interval estimate. Kedlaya, §13.2, (13.2.3)–(13.2.4). -/

@[expose] public section
namespace Patience.Sharp

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def tzSiftOptimalCoordinate (R a : ℕ) : ℝ :=
  (μ a : ℝ) / (a.totient : ℝ) / tzSiftSelbergMass R

private theorem tzSift_selbergMass_pos (R : ℕ) (hR : 2 ≤ R) :
    0 < tzSiftSelbergMass R := by
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  linarith [tzSift_log_le_two_selbergMass R (by omega)]

private theorem tzSift_optimalCoordinate_abs_sum (R : ℕ) (hR : 2 ≤ R) :
    (∑ a ∈ Icc 1 R, |tzSiftOptimalCoordinate R a|) = 1 := by
  have hp := tzSift_selbergMass_pos R hR
  calc
    _ = ∑ a ∈ Icc 1 R, ((μ a : ℝ)^2 / (a.totient : ℝ)) / tzSiftSelbergMass R := by
      refine sum_congr rfl fun a _ => ?_
      have ha : |(μ a : ℝ)| = (μ a : ℝ)^2 := by
        by_cases hs : Squarefree a
        · have hAbs : |(μ a : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hs
          rw [← sq_abs, hAbs, one_pow]
        · simp [moebius_eq_zero_of_not_squarefree hs]
      simp [tzSiftOptimalCoordinate, abs_of_pos hp, abs_div, ha]
    _ = 1 := by rw [← sum_div, ← tzSiftSelbergMass, div_self hp.ne']

private theorem tzSift_optimalWeight_one (R : ℕ) (hR : 2 ≤ R) :
    tzSiftMoebiusWeight R (tzSiftOptimalCoordinate R) 1 = 1 := by
  have hp := tzSift_selbergMass_pos R hR
  simp only [tzSiftMoebiusWeight, Nat.cast_one, one_mul, one_dvd, ite_true, Nat.div_one]
  calc
    _ = ∑ n ∈ Icc 1 R, ((μ n : ℝ)^2 / (n.totient : ℝ)) / tzSiftSelbergMass R := by
      refine sum_congr rfl fun n _ => ?_
      unfold tzSiftOptimalCoordinate
      ring
    _ = _ := by rw [← sum_div, ← tzSiftSelbergMass, div_self hp.ne']

private theorem tzSift_optimalWeight_abs (R : ℕ) (hR : 2 ≤ R) (d : ℕ) :
    |tzSiftMoebiusWeight R (tzSiftOptimalCoordinate R) d| ≤ d := by
  rw [tzSiftMoebiusWeight, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity)]
  have hsum := abs_sum_le_sum_abs
    (f := fun n => if d ∣ n then (μ (n / d) : ℝ) * tzSiftOptimalCoordinate R n else 0)
    (s := Icc 1 R)
  calc
    _ ≤ (d : ℝ) * ∑ n ∈ Icc 1 R,
          |if d ∣ n then (μ (n / d) : ℝ) * tzSiftOptimalCoordinate R n else 0| :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (d : ℝ) * ∑ n ∈ Icc 1 R, |tzSiftOptimalCoordinate R n| := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
      by_cases hn : d ∣ n
      · have hμ : |(μ (n / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        simp only [ite_eq_left hn, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hμ
      · simp [hn]
    _ = d := by rw [tzSift_optimalCoordinate_abs_sum R hR, mul_one]

private theorem tzSift_optimalWeight_main (R : ℕ) (hR : 2 ≤ R) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        tzSiftMoebiusWeight R (tzSiftOptimalCoordinate R) d *
          tzSiftMoebiusWeight R (tzSiftOptimalCoordinate R) e / (d.lcm e : ℝ)) =
    (tzSiftSelbergMass R)⁻¹ := by
  rw [tzSift_lcm_diagonal]
  have hS := tzSift_selbergMass_pos R hR
  calc
    _ = ∑ a ∈ Icc 1 R, (a.totient : ℝ) * (tzSiftOptimalCoordinate R a)^2 := by
      refine sum_congr rfl fun a ha => ?_
      rw [tzSiftWeight_coordinates R (tzSiftOptimalCoordinate R) ha]
    _ = ∑ a ∈ Icc 1 R, ((μ a : ℝ)^2 / (a.totient : ℝ)) / (tzSiftSelbergMass R)^2 := by
      refine sum_congr rfl fun a ha => ?_
      have hap : a.totient ≠ 0 := (Nat.totient_pos.mpr (show 0 < a from (mem_Icc.mp ha).1)).ne'
      have hac : (a.totient : ℝ) ≠ 0 := by exact_mod_cast hap
      unfold tzSiftOptimalCoordinate
      field_simp
    _ = _ := by
      rw [← sum_div, ← tzSiftSelbergMass]
      field_simp

/-- Actual finite count of integers surviving all primes up to R, using
the optimized one-dimensional Selberg coefficients. -/
theorem tzSiftedWindow_card_bound (U V R : ℕ) (hR : 2 ≤ R) :
    ((tzSiftedWindow U V R).card : ℝ) ≤
      (V : ℝ) / tzSiftSelbergMass R + (R : ℝ) ^ 4 := by
  let w := tzSiftMoebiusWeight R (tzSiftOptimalCoordinate R)
  have hcard : ((Icc 1 R).card : ℝ) ≤ R := by
    simp
  have hmass : (∑ d ∈ Icc 1 R, |w d|) ≤ (R : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, (R : ℝ) := by
        refine sum_le_sum fun d hd => (tzSift_optimalWeight_abs R hR d).trans ?_
        exact_mod_cast (mem_Icc.mp hd).2
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, pow_two]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hmain :
      (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (d.lcm e : ℝ)) =
        (tzSiftSelbergMass R)⁻¹ := tzSift_optimalWeight_main R hR
  calc
    _ ≤ (V : ℝ) * (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (d.lcm e : ℝ)) +
        (∑ d ∈ Icc 1 R, |w d|)^2 :=
      tzSiftedWindow_le_lambda_square U V R w (by omega) (tzSift_optimalWeight_one R hR)
    _ ≤ _ := by
      rw [hmain, ← div_eq_mul_inv]
      have herr : (∑ d ∈ Icc 1 R, |w d|)^2 ≤ (R : ℝ)^4 :=
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hmass 2).trans_eq
          (by ring)
      linarith only [herr]

/-- Multiplying the literal rough count by log R pays only the stated
fixed additive R^5 error. This is the fixed-character pre-sieve gain. -/
theorem tzSiftedWindow_log_card_bound (U V R : ℕ) (hR : 2 ≤ R) :
    Real.log (R : ℝ) * ((tzSiftedWindow U V R).card : ℝ) ≤
      2 * (V : ℝ) + (R : ℝ)^5 := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRl : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hSp := tzSift_selbergMass_pos R hR
  have hv : 0 ≤ (V : ℝ) := by positivity
  calc
    _ ≤ Real.log (R : ℝ) * ((V : ℝ) / tzSiftSelbergMass R + (R : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (tzSiftedWindow_card_bound U V R hR) hRl
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ ?_
      · calc
          _ ≤ (2 * tzSiftSelbergMass R) * ((V : ℝ) / tzSiftSelbergMass R) :=
            mul_le_mul_of_nonneg_right (tzSift_log_le_two_selbergMass R (by omega))
              (div_nonneg hv hSp.le)
          _ = _ := by field_simp
      · calc
          _ ≤ (R : ℝ) * (R : ℝ)^4 :=
            mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hRp).trans (by linarith))
              (by positivity)
          _ = _ := by ring

end Patience.Sharp
