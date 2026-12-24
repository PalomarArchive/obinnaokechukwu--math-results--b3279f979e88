module
public import Patience.DigitChainEncode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
/-! # Absolute row mass of the integer chain inverse -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

theorem impulse_total {n : ℕ} (k : ℕ) (u : Lane) :
    ∑ j : Idx n, |impulse k u j| ≤ 1 := by
  by_cases h : k<n
  · let i : Idx n := (⟨k,h⟩,u)
    have hi (j : Idx n) : impulse k u j = if i=j then 1 else 0 := by
      simp [impulse,i,Prod.ext_iff,Fin.ext_iff]
    simp only [hi,apply_ite abs,abs_one,abs_zero,Finset.sum_ite_eq, Finset.mem_univ,ite_true,le_refl]
  · have hn (j : Idx n) : k ≠ j.1.val := by have := j.1.isLt; omega
    simp [impulse,hn]

theorem row_mass_le {n : ℕ} (k : ℕ) (u : Lane) :
    ∑ j : Idx n, |row k u j| ≤ (2:ℤ)^(k+1)-1 := by
  induction k generalizing u with
  | zero => simpa [row] using impulse_total (n:=n) 0 u
  | succ k ih =>
    have hstep (j : Idx n) :
        |row (k+1) u j| ≤ |impulse (k+1) u j| + ∑ t : Fin 2, |row k (u.1,t) j| :=
      (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    refine le_trans (Finset.sum_le_sum fun j _ => hstep j) ?_
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    simp only [Fin.sum_univ_two]
    have hi := impulse_total (n:=n) (k+1) u
    have h0 := ih (u.1,0)
    have h1 := ih (u.1,1)
    rw [pow_succ (2:ℤ) (k+1)]
    linarith

theorem R_row_abs_lt {n : ℕ} (i : Idx n) :
    ∑ j : Idx n, |R n i j| < (2:ℤ)^(i.1.val+1) := by
  have he := row_mass_le (n:=n) i.1.val i.2
  change (∑ j : Idx n, |row i.1.val i.2 j|) < _
  omega
end Patience.DigitChain
