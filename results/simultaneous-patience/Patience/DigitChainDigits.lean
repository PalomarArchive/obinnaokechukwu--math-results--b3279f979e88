module
public import Patience.DigitChainWeights
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Greedy digits in the delayed alphabet -/
@[expose] public section
namespace Patience.DigitChain
open Finset
open scoped BigOperators

theorem digitWeight_pos (n : ℕ) : 0 < digitWeight n := by cases n <;> simp [digitWeight]

/-- Expand a bounded integer with digits at most four; the final digit is the
integer quotient by the largest available weight, as in the construction. -/
theorem greedy (n x : ℕ) (hx : x < digitWeight (n+1)) :
    ∃ a : Fin (n+1) → Fin 5, x = ∑ i : Fin (n+1), digitWeight i.val * (a i).val := by
  induction n generalizing x with
  | zero =>
    have h5 : x < 5 := by simpa [digitWeight] using hx
    exact ⟨fun _ => ⟨x,h5⟩,by simp [digitWeight]⟩
  | succ n ih =>
    let d := digitWeight (n+1)
    have hd : 0<d := digitWeight_pos _
    have hb : x < 5*d := by change x < 4*d+1 at hx; omega
    let b : Fin 5 := ⟨x/d, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hb)⟩
    obtain ⟨a,ha⟩ := ih (x%d) (Nat.mod_lt _ hd)
    refine ⟨Fin.snoc a b, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.val_castSucc,Fin.snoc_last,Fin.val_last,← ha]
    exact (Nat.mod_add_div x d).symm

/-- Natural level enumerator going backwards from L through its even levels. -/
def digitLevel {L M : ℕ} (h : M ≤ L) (t : Fin (M+1)) : Fin (2*L+1) :=
  ⟨2*(L-t.val),by omega⟩

theorem digitLevel_injective {L M : ℕ} (h : M ≤ L) : Function.Injective (digitLevel h) := by
  intro i j e
  have h' := congrArg Fin.val e
  change 2*(L-i.val)=2*(L-j.val) at h'
  apply Fin.ext
  have := i.isLt; have := j.isLt; omega

theorem digitLevel_weight {L M : ℕ} (h : M ≤ L) (t : Fin (M+1)) (u : Lane) :
    weights (2*L+1) (digitLevel h t,u) = (digitWeight t.val : ℤ) := by
  change back (2*L+1-1-2*(L-t.val)) = _
  have := t.isLt
  rw [show 2*L+1-1-2*(L-t.val)=2*t.val by omega,back_even]

/-- Fix an order on the two pairs; the first d positions represent d ones. -/
def laneIndex (u : Lane) := 2*u.1.val + u.2.val
def laneBit (d : Fin 5) (u : Lane) : ℤ := if laneIndex u < d.val then 1 else 0

theorem laneBit_sum (d : Fin 5) : ∑ u : Lane, laneBit d u = (d.val : ℤ) := by
  fin_cases d <;> decide

end Patience.DigitChain
