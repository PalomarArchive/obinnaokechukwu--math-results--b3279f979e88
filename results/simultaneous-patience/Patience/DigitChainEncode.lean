module
public import Patience.DigitChainDigits
import Mathlib.Tactic.Ring

/-! # Exact binary encoding of a spike plus delayed independent digits -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [DecidableEq ι] {L M : ℕ}

/-- The four binary lanes in each active digit level are independent between columns. -/
def residual (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (i : Idx (2*L+1)) (j : ι) : ℤ :=
  ∑ t : Fin (M+1), if i.1 = digitLevel h t then laneBit (a j t) i.2 else 0

omit [DecidableEq ι] in
theorem residual_at (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (t : Fin (M+1))
    (u : Lane) (j : ι) : residual h a (digitLevel h t,u) j = laneBit (a j t) u := by
  simp [residual, (digitLevel_injective h).eq_iff]

omit [DecidableEq ι] in
theorem residual_off (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (i : Idx (2*L+1)) (j : ι)
    (hn : ∀ t, i.1 ≠ digitLevel h t) : residual h a i j = 0 := by simp [residual,hn]

/-- Top spike plus the delayed digit columns. -/
def encoder (h : M ≤ L) (b : ι) (a : ι → Fin (M+1) → Fin 5) :
    Matrix (Idx (2*L+1)) ι ℤ :=
  Matrix.of fun i j => (if i.1.val=0 ∧ j=b then 1 else 0) + residual h a i j

theorem encoder_binary (h : M < L) (b : ι) (a : ι → Fin (M+1) → Fin 5)
    (i : Idx (2*L+1)) (j : ι) : encoder h.le b a i j = 0 ∨ encoder h.le b a i j = 1 := by
  obtain ⟨k,u⟩ := i
  by_cases ex : ∃ t, k = digitLevel h.le t
  · obtain ⟨t,rfl⟩ := ex
    have ne : (digitLevel h.le t).val ≠ 0 := by change 2*(L-t.val) ≠ 0; have := t.isLt; omega
    have hb : ¬ ((digitLevel h.le t).val=0 ∧ j=b) := fun z => ne z.1
    simp only [encoder,of_apply,hb,ite_false,zero_add,residual_at,laneBit]; split <;> simp
  · have hn : ∀ t, k ≠ digitLevel h.le t := by simpa using ex
    simp only [encoder, of_apply,residual_off h.le a (k,u) j hn,add_zero]
    split <;> simp

theorem impulse_sum (L : ℕ) (b j : ι) :
    (∑ i : Idx (2*L+1), (if i.1.val=0 ∧ j=b then (1:ℤ) else 0)*weights _ i) =
      if j=b then 4*(digitWeight L : ℤ) else 0 := by
  by_cases hb : j=b
  · have hz (k : Fin (2*L+1)) : k.val=0 ↔ k=0 := by simp
    simp [hb,Fintype.sum_prod_type,hz,weights,dist,back_even]
  · simp [hb]

omit [DecidableEq ι] in
theorem residual_sum (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (j : ι) :
    (∑ i : Idx (2*L+1), residual h a i j * weights _ i) =
      ∑ t : Fin (M+1), (digitWeight t.val : ℤ) * (a j t).val := by
  simp only [residual,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have he (u : Lane) : (∑ l : Fin (2*L+1), (if l=digitLevel h t then laneBit (a j t) u else 0) *
      weights (2*L+1) (l,u)) = laneBit (a j t) u * (digitWeight t.val : ℤ) := by
    simp [ite_mul,digitLevel_weight]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [he]
  rw [← Finset.sum_mul,laneBit_sum,mul_comm]

/-- Multiplicative orientation matches P=R*U of the matrix-game proof. -/
theorem encode_target [Fintype ι] (h : M < L) (b : ι) (x : ι → ℕ)
    (hx : ∀ j, x j < digitWeight (M+1)) :
    ∃ U : Matrix (Idx (2*L+1)) ι ℤ, (∀ i j, U i j=0 ∨ U i j=1) ∧
      ∀ j, ((R _ * U)ᵀ *ᵥ eta _) j = (if j=b then 4*(digitWeight L : ℤ) else 0) + x j := by
  choose a ha using fun j => greedy M (x j) (hx j)
  refine ⟨encoder h.le b a, encoder_binary h b a, fun j => ?_⟩
  rw [transpose_mul, ← mulVec_mulVec,transpose_R_eta]
  change (∑ i : Idx (2*L+1), ((if i.1.val=0 ∧ j=b then 1 else 0) + residual h.le a i j) *
    weights _ i) = _
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,impulse_sum,residual_sum]
  congr 1
  exact_mod_cast (ha j).symm
end Patience.DigitChain
