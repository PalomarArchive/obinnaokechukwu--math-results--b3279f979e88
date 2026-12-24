module
public import Patience.ButsonMinorPointTZSieveDiagonal
import Mathlib.Tactic

/-! Finite Möbius inversion on the truncated upper-divisibility incidence
matrix; the inversion defining Selberg's optimized coefficients, §13.2. -/

@[expose] public section
namespace Patience.Sharp

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem tzSift_mobius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [coe_mul_zeta_apply] at h
  by_cases hn : n = 1
  · simp [hn]
  · simpa [hn, one_apply_ne hn] using h

private theorem tzSift_mobius_incidence {R l n : ℕ}
    (hl : l ∈ Icc 1 R) (hn : n ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R, if l ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) else 0) =
      if l = n then 1 else 0 := by
  have hl0 : 0 < l := (mem_Icc.mp hl).1
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hnR := (mem_Icc.mp hn).2
  by_cases hln : l ∣ n
  · have hidx :
        (Icc 1 R).filter (fun d => l ∣ d ∧ d ∣ n) =
        n.divisors.filter (fun d => l ∣ d) := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      refine ⟨fun h => ⟨⟨h.2.2, hn0.ne'⟩, h.2.1⟩, fun h => ⟨⟨?_, ?_⟩, h.2, h.1.1⟩⟩
      · exact Nat.pos_of_dvd_of_pos h.1.1 hn0
      · exact (Nat.le_of_dvd hn0 h.1.1).trans hnR
    have hswap :
        (∑ d ∈ n.divisors, if l ∣ d then (μ (n / d) : ℝ) else 0) =
        ∑ d ∈ n.divisors, if d ∣ n / l then (μ d : ℝ) else 0 := by
      rw [← Nat.sum_div_divisors n (fun d => if d ∣ n / l then (μ d : ℝ) else 0)]
      refine sum_congr rfl fun d hd => ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      have htest : l ∣ d ↔ n / d ∣ n / l := by
        rw [Nat.dvd_div_iff_mul_dvd hln, Nat.mul_comm l,
          ← Nat.dvd_div_iff_mul_dvd (Nat.div_dvd_of_dvd hdn),
          Nat.div_div_self hdn hn0.ne']
      simp [htest]
    have hq : n / l = 1 ↔ l = n := by
      constructor
      · intro h
        have hmul := Nat.div_mul_cancel hln
        rw [h, one_mul] at hmul
        exact hmul
      · rintro rfl
        exact Nat.div_self hl0
    rw [← sum_filter, hidx, sum_filter, hswap, ← sum_filter,
      Nat.divisors_filter_dvd_of_dvd hn0.ne' (Nat.div_dvd_of_dvd hln),
      tzSift_mobius_divisor_sum]
    simp [hq]
  · have hne : l ≠ n := fun h => hln (h ▸ dvd_refl l)
    rw [ite_eq_right hne]
    exact sum_eq_zero fun d _ => ite_eq_right (fun h => hln (h.1.trans h.2))

/-- Optimal-weight coordinates are inverted with the actual Möbius function. -/
noncomputable def tzSiftMoebiusWeight (R : ℕ) (x : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * ∑ n ∈ Icc 1 R, if d ∣ n then (μ (n / d) : ℝ) * x n else 0

/-- The chosen coefficients have exactly the input diagonal coordinates. -/
theorem tzSiftWeight_coordinates (R : ℕ) (x : ℕ → ℝ) {l : ℕ}
    (hl : l ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R, if l ∣ d then tzSiftMoebiusWeight R x d / d else 0) = x l := by
  calc
    _ = ∑ d ∈ Icc 1 R, ∑ n ∈ Icc 1 R,
          if l ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) * x n else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1).ne'
      by_cases hh : l ∣ d
      · simp [hh, tzSiftMoebiusWeight, hd0, mul_comm]
      · simp [hh]
    _ = ∑ n ∈ Icc 1 R, ∑ d ∈ Icc 1 R,
          if l ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) * x n else 0 := sum_comm
    _ = ∑ n ∈ Icc 1 R,
          (∑ d ∈ Icc 1 R, if l ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) else 0) * x n := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    _ = ∑ n ∈ Icc 1 R, if l = n then x n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [tzSift_mobius_incidence hl hn]
      split_ifs <;> simp
    _ = x l := by simp [sum_ite_eq, hl]

end Patience.Sharp
