module
public import Patience.DigitChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
/-! # Exact alternating weights of the four-lane chain
Distance from the final level indexes the backward solve. For the paper's
even terminal level this is the same parity as indexing from level zero. -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

def bit (d : ℕ) : ℤ := if d%2 = 0 then 1 else 0
def back : ℕ → ℤ
  | 0 => 1
  | d+1 => bit (d+1) - 2 * back d
def digitWeight : ℕ → ℕ
  | 0 => 1
  | d+1 => 4*digitWeight d + 1

theorem back_even (d : ℕ) : back (2*d) = (digitWeight d : ℤ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega]
    have he : (2*d+1+1)%2=0 := by omega
    have ho : (2*d+1)%2≠0 := by omega
    simp only [back,bit,he,ho,ite_true,ite_false,ih,digitWeight,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]; ring

theorem back_odd (d : ℕ) : back (2*d+1) = -2*(digitWeight d : ℤ) := by
  simp [back,bit,back_even]

def dist {n : ℕ} (i : Idx n) := n-1-i.1.val
def eta (n : ℕ) (i : Idx n) : ℤ := bit (dist i)
def weights (n : ℕ) (i : Idx n) : ℤ := back (dist i)

theorem eta_even_level (L : ℕ) (i : Idx (2*L+1)) :
    eta (2*L+1) i = if i.1.val % 2 = 0 then 1 else 0 := by
  have h := i.1.isLt
  have he : (2*L-i.1.val)%2=0 ↔ i.1.val%2=0 := by omega
  simp [eta,bit,dist,he]

theorem eta_binary (n : ℕ) (i : Idx n) : eta n i = 0 ∨ eta n i = 1 := by
  simp [eta,bit]; omega

private theorem sum_pair {n : ℕ} (f : Idx n → ℤ) (p : Fin n) (g : Fin 2) :
    (∑ j : Idx n, if j.1=p ∧ j.2.1=g then f j else 0) = ∑ t : Fin 2, f (p,g,t) := by
  fin_cases g <;> simp [Fintype.sum_prod_type,ite_and]

theorem transpose_S_weights (n : ℕ) : (S n)ᵀ *ᵥ weights n = eta n := by
  classical
  funext i
  change (∑ j : Idx n, S n j i * weights n j) = eta n i
  by_cases h : i.1.val+1 < n
  · let p : Fin n := ⟨i.1.val+1,h⟩
    have hS (j : Idx n) : S n j i = (if j=i then 1 else 0) +
        (if j.1=p ∧ j.2.1=i.2.1 then 1 else 0) := by
      by_cases e : j=i
      · subst j; simp [S,p,Fin.ext_iff]
      · simp [S,e,p,Fin.ext_iff]
    simp only [hS,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ,ite_true,sum_pair]
    let d := n-1-p.val
    have hd : dist i = d+1 := by dsimp [dist,d,p]; omega
    change back (dist i) + (∑ _ : Fin 2, back d) = bit (dist i)
    rw [hd]
    simp [back]
  · have he (j : Idx n) : S n j i = if j=i then 1 else 0 := by
      have hn : j.1.val ≠ i.1.val+1 := by have := j.1.isLt; omega
      simp [S,hn]
    simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hd : dist i=0 := by dsimp [dist]; omega
    simp [weights,eta,hd,back,bit]

/-- The displayed scalar solution is exactly the transpose of the concrete inverse applied to η. -/
theorem transpose_R_eta (n : ℕ) : (R n)ᵀ *ᵥ eta n = weights n := by
  rw [← transpose_S_weights n, mulVec_mulVec, ← transpose_mul,S_mul_R,transpose_one,one_mulVec]

theorem last_weight (L : ℕ) (u : Lane) :
    ((R (L+1))ᵀ *ᵥ eta (L+1)) (Fin.last L,u) = 1 := by
  simp [transpose_R_eta, weights, dist,back]
end Patience.DigitChain
