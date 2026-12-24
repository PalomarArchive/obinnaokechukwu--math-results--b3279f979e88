module
public import Patience.ButsonMinorPointTZSieveInterval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Selberg's finite square majorant on the actual rough integers, in the
one-dimensional case (g(d)=d^{-1}). See Kedlaya, §13.2. -/

@[expose] public section
namespace Patience.Sharp

open Finset Classical
noncomputable section

/-- The interval U < n ≤ U+V after removing multiples of primes ≤ R.
Naturally this includes 1 when 1 is in the interval. -/
def tzSiftedWindow (U V R : ℕ) : Finset ℕ :=
  (Ioc U (U + V)).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → R < p)

private theorem tzSiftedWindow_sq_eq_one {U V R n : ℕ} {w : ℕ → ℝ}
    (hR : 1 ≤ R) (hw : w 1 = 1) (hn : n ∈ tzSiftedWindow U V R) :
    (∑ d ∈ Icc 1 R, if d ∣ n then w d else 0) ^ 2 = 1 := by
  have hs := (mem_filter.mp (show n ∈ (Ioc U (U + V)).filter
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → R < p) from hn)).2
  have hd (d : ℕ) (hd : d ∈ Icc 1 R) : (d ∣ n) = (d = 1) := by
    have hdR := mem_Icc.mp hd
    apply propext
    refine ⟨fun hdn => ?_, fun h => h ▸ one_dvd n⟩
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpR : p ≤ R := (Nat.le_of_dvd (by omega : 0 < d) hpd).trans hdR.2
    exact (not_lt_of_ge hpR) (hs p hp (hpd.trans hdn))
  have h1 : 1 ∈ Icc 1 R := mem_Icc.mpr ⟨le_rfl, hR⟩
  calc
    (∑ d ∈ Icc 1 R, if d ∣ n then w d else 0) ^ 2 =
        (∑ d ∈ Icc 1 R, if d = 1 then w d else 0) ^ 2 := by
      congr 1
      exact sum_congr rfl fun d h => by simp [hd d h]
    _ = 1 := by simp [sum_ite_eq' _ _ _, h1, hw]

private theorem tzSiftedWindow_quad_identity (U V R : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Ioc U (U + V), (∑ d ∈ Icc 1 R, if d ∣ n then w d else 0) ^ 2) =
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
      w d * w e * (((Ioc U (U + V)).filter (fun n => d.lcm e ∣ n)).card : ℝ) := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h (n : ℕ) :
      (if d ∣ n then w d else 0) * (if e ∣ n then w e else 0) =
        if d.lcm e ∣ n then w d * w e else 0 := by
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
  simp_rw [h, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm (_ : ℝ) (w d * w e)]

/-- The rough count is bounded by the literal lcm quadratic main term and
the sum of the absolute coefficient-pair errors. -/
theorem tzSiftedWindow_le_lambda_square (U V R : ℕ) (w : ℕ → ℝ)
    (hR : 1 ≤ R) (hw : w 1 = 1) :
    ((tzSiftedWindow U V R).card : ℝ) ≤
      (V : ℝ) * (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (d.lcm e : ℝ)) +
      (∑ d ∈ Icc 1 R, |w d|) ^ 2 := by
  calc
    ((tzSiftedWindow U V R).card : ℝ) =
        ∑ n ∈ tzSiftedWindow U V R, (∑ d ∈ Icc 1 R, if d ∣ n then w d else 0) ^ 2 := by
      rw [sum_congr rfl (fun _ hn => tzSiftedWindow_sq_eq_one hR hw hn)]
      simp
    _ ≤ ∑ n ∈ Ioc U (U + V), (∑ d ∈ Icc 1 R, if d ∣ n then w d else 0) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (by exact filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        w d * w e * (((Ioc U (U + V)).filter (fun n => d.lcm e ∣ n)).card : ℝ) :=
      tzSiftedWindow_quad_identity U V R w
    _ ≤ ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        ((V : ℝ) * (w d * w e / (d.lcm e : ℝ)) + |w d| * |w e|) := by
      refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      have he' : 0 < e := (mem_Icc.mp he).1
      have hrem := tzSiftInterval_dvd_remainder U V (d.lcm e) (Nat.lcm_pos hd' he')
      have hmul := mul_le_mul_of_nonneg_left hrem (abs_nonneg (w d * w e))
      rw [mul_one, ← abs_mul, abs_mul (w d) (w e)] at hmul
      have hs := (le_abs_self _).trans hmul
      linarith only [hs, show (V : ℝ) * (w d * w e / (d.lcm e : ℝ)) =
          w d * w e * ((V : ℝ) / (d.lcm e : ℝ)) by ring]
    _ = _ := by simp_rw [sum_add_distrib, pow_two, sum_mul, mul_sum]

end

end Patience.Sharp
