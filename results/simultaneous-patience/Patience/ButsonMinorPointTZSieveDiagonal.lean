module
public import Patience.ButsonMinorPointTZSieveQuadratic
import Mathlib.Tactic

/-! The diagonal form of the Selberg sieve for g(d)=1/d.
Kedlaya, §13.2, diagonal variables before (13.2.3). -/

@[expose] public section
namespace Patience.Sharp

open Finset

private theorem tzSift_totient_gcd (R d e : ℕ) (hd : d ∈ Icc 1 R) :
    (d.gcd e : ℝ) =
      ∑ l ∈ Icc 1 R, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) else 0 := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hne : d.gcd e ≠ 0 := (Nat.gcd_pos_of_pos_left e hd0).ne'
  have heq : (Icc 1 R).filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
    ext l
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun h => ⟨h.2, hne⟩, fun h => ⟨⟨?_, ?_⟩, h.1⟩⟩
    · exact Nat.pos_of_dvd_of_pos h.1.1 hd0
    · exact (Nat.le_of_dvd hd0 h.1.1).trans (mem_Icc.mp hd).2
  rw [← sum_filter, heq]
  exact_mod_cast (Nat.sum_totient (d.gcd e)).symm

/-- The literal lcm kernel diagonalizes into square divisor waves. -/
theorem tzSift_lcm_diagonal (R : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (d.lcm e : ℝ)) =
      ∑ l ∈ Icc 1 R, (l.totient : ℝ) *
        (∑ d ∈ Icc 1 R, if l ∣ d then w d / d else 0) ^ 2 := by
  calc
    _ = ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
          (w d / d) * (w e / e) * (d.gcd e : ℝ) := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      have he' : 0 < e := (mem_Icc.mp he).1
      have hmul : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * e := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
      have hec : (e : ℝ) ≠ 0 := by exact_mod_cast he'.ne'
      have hlc : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd' he').ne'
      field_simp [hdc, hec, hlc]
      linear_combination -(w d * w e) * hmul
    _ = ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, ∑ l ∈ Icc 1 R,
          if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (w d / d) * (w e / e) else 0 := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e _ => ?_
      rw [tzSift_totient_gcd R d e hd, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : l ∣ d ∧ l ∣ e <;> simp [h, mul_assoc, mul_comm, mul_left_comm]
    _ = ∑ d ∈ Icc 1 R, ∑ l ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
          if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (w d / d) * (w e / e) else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ l ∈ Icc 1 R, ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
          if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * (w d / d) * (w e / e) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      simp_rw [pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he, mul_assoc]

end Patience.Sharp
