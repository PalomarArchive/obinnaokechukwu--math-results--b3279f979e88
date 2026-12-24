module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-! # The finite weighted shift
The nilpotent matrix in the Euler-tour block basis shifts one coordinate at a time.
Its exact geometric inverse, including the last-to-first coefficient, is computed here.
-/

@[expose] public section
namespace Patience.Tour
variable {R : Type*} [Ring R]
open Finset
noncomputable section

/-- The weighted subdiagonal at distance `k`, carrying the weight `b^k`. -/
def band (n : ℕ) (b : R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + k then b ^ k else 0

@[simp] theorem band_apply (n : ℕ) (b : R) (k : ℕ) (i j : Fin n) :
    band n b k i j = if (i : ℕ) = (j : ℕ) + k then b ^ k else 0 := rfl

@[simp] theorem band_zero (n : ℕ) (b : R) : band n b 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · have hn : (i : ℕ) ≠ (j : ℕ) := fun hij => h (Fin.ext hij)
    simp [h, hn]

theorem band_mul (n : ℕ) (b : R) (k l : ℕ) :
    band n b k * band n b l = band n b (k + l) := by
  ext i j
  rw [Matrix.mul_apply, band_apply]
  by_cases h : (i : ℕ) = (j : ℕ) + (k + l)
  · rw [ite_eq_left h]
    let t : Fin n := ⟨(j : ℕ) + l, by have := i.isLt; omega⟩
    have ht : (t : ℕ) = (j : ℕ) + l := rfl
    have hi : (i : ℕ) = (t : ℕ) + k := by omega
    rw [Finset.sum_eq_single t]
    · simp [ht, hi, pow_add]
    · intro u _ hu
      have : (u : ℕ) ≠ (j : ℕ) + l := fun e => hu (Fin.ext (e.trans ht.symm))
      simp [this]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    by_cases ht : (u : ℕ) = (j : ℕ) + l
    · have hi : (i : ℕ) ≠ (u : ℕ) + k := by omega
      simp [hi]
    · simp [ht]

/-- Powers of the weighted shift are its weighted subdiagonals. -/
theorem shift_pow (n : ℕ) (b : R) (k : ℕ) : band n b 1 ^ k = band n b k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, band_mul]

theorem shift_nilpotent (n : ℕ) (b : R) : band n b 1 ^ n = 0 := by
  rw [shift_pow]
  ext i j
  have h : (i : ℕ) ≠ (j : ℕ) + n := by have := i.isLt; omega
  simp [h]

/-- Finite geometric inverse of one minus the weighted forward shift. -/
def resolvent (n : ℕ) (b : R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ range n, band n b 1 ^ k

theorem shift_resolvent_twoSided (n : ℕ) (b : R) :
    (1 - band n b 1) * resolvent n b = 1 ∧ resolvent n b * (1 - band n b 1) = 1 := by
  simp [resolvent, mul_neg_geom_sum, geom_sum_mul_neg, shift_nilpotent]

theorem resolvent_apply (n : ℕ) (b : R) (i j : Fin n) :
    resolvent n b i j = if (j : ℕ) ≤ (i : ℕ) then b ^ ((i : ℕ) - (j : ℕ)) else 0 := by
  classical
  simp only [resolvent, Matrix.sum_apply, shift_pow, band_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left h, Finset.sum_eq_single ((i : ℕ) - (j : ℕ))]
    · rw [ite_eq_left (by omega)]
    · intro k _ hk
      exact ite_eq_right (by omega)
    · intro hnot
      simp only [Finset.mem_range] at hnot
      have := i.isLt
      omega
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (by omega)

theorem resolvent_last_first (s : ℕ) (b : R) :
    resolvent (s + 1) b (Fin.last s) 0 = b ^ s := by
  simp [resolvent_apply]

end
end Patience.Tour
