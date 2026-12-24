module
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Four-coordinate binary chains
Each level contains two pairs. Rows of the binary matrix read their own
coordinate and both coordinates in the same pair on the preceding level.
The inverse is constructed over the integers, one row at a time. -/

@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators
abbrev Lane := Fin 2 × Fin 2
abbrev Idx (n : ℕ) := Fin n × Lane

/-- The integer impulse at one coordinate, admitting natural-number level arguments. -/
def impulse {n : ℕ} (k : ℕ) (u : Lane) (j : Idx n) : ℤ :=
  if k = j.1.val ∧ u = j.2 then 1 else 0

/-- Integer rows of the inverse filter; subtract the two previous-level rows of the pair. -/
def row {n : ℕ} : ℕ → Lane → Idx n → ℤ
  | 0, u, j => impulse 0 u j
  | k+1, u, j => impulse (k+1) u j - ∑ t : Fin 2, row k (u.1,t) j

/-- The synthesized inverse matrix. -/
def R (n : ℕ) : Matrix (Idx n) (Idx n) ℤ := of fun i j => row i.1.val i.2 j

/-- The actual binary matrix, not its formal inverse. -/
def S (n : ℕ) : Matrix (Idx n) (Idx n) ℤ := of fun i j =>
  if i = j ∨ (i.1.val = j.1.val+1 ∧ i.2.1 = j.2.1) then 1 else 0

theorem S_binary {n : ℕ} (i j : Idx n) : S n i j = 0 ∨ S n i j = 1 := by
  simp only [S, of_apply]; split <;> simp

private theorem step_zero {n : ℕ} (i : Idx n) (hi : i.1.val = 0) (j : Idx n) :
    S n i j = if i = j then 1 else 0 := by simp [S,hi]
private theorem step_succ {n : ℕ} (i : Idx n) (k : Fin n) (hi : i.1.val = k.val+1)
    (j : Idx n) : S n i j = (if i = j then 1 else 0) +
      (if k = j.1 ∧ i.2.1 = j.2.1 then 1 else 0) := by
  by_cases h : i = j
  · subst j
    have hn : k ≠ i.1 := by intro e; have he := congrArg Fin.val e; omega
    simp [S,hn]
  · simp [S,h,hi,Fin.ext_iff]

/-- The recursion is a right inverse of the stated binary register. -/
theorem S_mul_R (n : ℕ) : S n * R n = 1 := by
  classical
  apply Matrix.ext; intro i j
  change (∑ l : Idx n, S n i l * R n l j) = (if i = j then 1 else 0)
  cases h : i.1.val with
  | zero =>
    simp only [step_zero i h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp [R,h,row,impulse, Prod.ext_iff,Fin.ext_iff]
  | succ k =>
    let p : Fin n := ⟨k, by have := i.1.isLt; omega⟩
    have hp : i.1.val = p.val+1 := h
    simp only [step_succ i p hp, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hs : (∑ l : Idx n, if p = l.1 ∧ i.2.1 = l.2.1 then R n l j else 0) =
        ∑ t : Fin 2, row k (i.2.1,t) j := by
      generalize i.2.1 = a
      fin_cases a <;> simp [Fintype.sum_prod_type, R,p,ite_and]
    rw [hs]
    simp [R,h,row,impulse, Prod.ext_iff,Fin.ext_iff]

theorem R_mul_S (n : ℕ) : R n * S n = 1 := mul_eq_one_comm.mp (S_mul_R n)

theorem S_unit (n : ℕ) : IsUnit (S n) := .of_mul_eq_one _ (S_mul_R n)
end Patience.DigitChain
