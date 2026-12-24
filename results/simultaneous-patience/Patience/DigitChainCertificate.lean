module
public import Patience.DigitChainTotals
/-! # One binary matrix realizes its target and all spike error bounds -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : ℕ}

theorem encoder_total_error (h : M ≤ L) (b : ι) (a : ι → Fin (M+1) → Fin 5)
    (hm : 128*Fintype.card ι ≤ 2^(2*(L-M))) :
    64*(∑ j, |(∑ i, (R (2*L+1) * encoder h b a) i j) - (if j=b then gamma L else 0)|) ≤
      2*target L := by
  let e (i : Idx (2*L+1)) (j : ι) : ℤ :=
    (R (2*L+1) * encoder h b a) i j - (if j=b then (-2:ℤ)^i.1.val else 0)
  have hv (j : ι) : (∑ i, (R (2*L+1) * encoder h b a) i j) - (if j=b then gamma L else 0) =
      ∑ i, e i j := by
    simp only [e,Finset.sum_sub_distrib]; by_cases hj : j=b <;> simp [hj,gamma]
  simp_rw [hv]
  have hcol := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Finset.abs_sum_le_sum_abs (fun i => e i j) Finset.univ)
  rw [Finset.sum_comm] at hcol
  have hrow := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => encoder_row_error h b a hm i)
  change (∑ i,64 * ∑ j, |e i j|) ≤ _ at hrow
  rw [← Finset.mul_sum] at hrow
  linarith [sum_scale_bound L]

theorem encoder_sum_error (h : M ≤ L) (b : ι) (a : ι → Fin (M+1) → Fin 5)
    (hm : 128*Fintype.card ι ≤ 2^(2*(L-M))) (hmT : 32*(Fintype.card ι : ℤ) ≤ target L) :
    16*(∑ j, |(∑ i, (R (2*L+1) * encoder h b a) i j) - 1 - (if j=b then gamma L else 0)|) ≤
      target L := by
  let e (j : ι) := (∑ i, (R (2*L+1) * encoder h b a) i j) - (if j=b then gamma L else 0)
  have hh := encoder_total_error h b a hm
  change 64*(∑ j,|e j|) ≤ _ at hh
  have he (j : ι) : |(∑ i, (R (2*L+1) * encoder h b a) i j) - 1 - (if j=b then gamma L else 0)| ≤
      |e j| + 1 := by
    simpa only [e, abs_one,sub_right_comm] using abs_sub (e j) 1
  have hx := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j)
  rw [Finset.sum_add_distrib] at hx
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hx
  linarith

/-- A single witness works for the exact target, every row, and the summed row.
Apply twice, independently, to obtain the paper's U and V. -/
theorem exists_controlled_encoder (h : M<L) (b : ι) (x : ι → ℕ)
    (hx : ∀ j, x j < digitWeight (M+1)) (hm : 128*Fintype.card ι ≤ 2^(2*(L-M)))
    (hmT : 32*(Fintype.card ι : ℤ) ≤ target L) :
    ∃ U : Matrix (Idx (2*L+1)) ι ℤ, (∀ i j, U i j=0 ∨ U i j=1) ∧
      (∀ j, ((R _ * U)ᵀ *ᵥ eta _) j = (if j=b then target L else 0) + x j) ∧
      (∀ i : Idx (2*L+1), 64*(∑ j, |(R (2*L+1)*U) i j -
        (if j=b then (-2:ℤ)^i.1.val else 0)|) ≤ (2:ℤ)^i.1.val) ∧
      16*(∑ j, |(∑ i, (R (2*L+1)*U) i j) - 1 - (if j=b then gamma L else 0)|) ≤ target L := by
  choose a ha using fun j => greedy M (x j) (hx j)
  refine ⟨encoder h.le b a,encoder_binary h b a,?_,encoder_row_error h.le b a hm,
    encoder_sum_error h.le b a hm hmT⟩
  intro j
  rw [transpose_mul,← mulVec_mulVec,transpose_R_eta]
  change (∑ i : Idx (2*L+1), ((if i.1.val=0 ∧ j=b then 1 else 0) + residual h.le a i j) *
    weights _ i) = _
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib,impulse_sum,residual_sum,target]
  congr 1
  exact_mod_cast (ha j).symm
end Patience.DigitChain
