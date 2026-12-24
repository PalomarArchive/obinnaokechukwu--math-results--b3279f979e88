module
public import Patience.OrdersProduct
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The order-36 sign table from a conference matrix over F₁₇ -/
open Matrix Finset
namespace Patience.Orders
noncomputable section
public abbrev F17 := ZMod 17
public abbrev CIdx := Option F17
public instance factPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

@[expose] public def conference : Matrix CIdx CIdx ℤ
  | none,none => 0
  | some x,some y => quadraticChar F17 (x-y)
  | _,_ => 1

private theorem odd17 : ringChar F17 ≠ 2 := by rw [ringChar.eq F17 17]; decide
private theorem chi_neg1 : quadraticChar F17 (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (by decide : (-1 : F17) ≠ 0)).2 ⟨4,by decide⟩

public theorem conference_symm : conferenceᵀ = conference := by
  ext i j
  cases i <;> cases j <;> try rfl
  rename_i a b
  simp only [Matrix.transpose_apply, conference]
  rw [show b-a=(-1)*(a-b) by ring,map_mul,chi_neg1,one_mul]

public theorem conference_diag (i : CIdx) : conference i i = 0 := by cases i <;> simp [conference]
public theorem conference_sign_off (i j : CIdx) (h : i ≠ j) : conference i j = 1 ∨ conference i j = -1 := by
  cases i <;> cases j <;> (try exact Or.inl rfl) <;> try contradiction
  rename_i a b
  have ha : a ≠ b := fun e => h (congrArg some e)
  change quadraticChar F17 (a-b)=1 ∨ quadraticChar F17 (a-b) = -1
  exact or_iff_not_imp_left.mpr (quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr ha)).2

public theorem conference_sq : conference * conference = 17 := by
  conv_lhs => lhs; rw [← conference_symm]
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
  cases i <;> cases j
  · simp [conference,F17,Matrix.ofNat_apply]
  · rename_i b
    simp only [conference,zero_mul,zero_add,one_mul,char_sum_translate odd17]
    simp [Matrix.ofNat_apply]
  · rename_i a
    simp only [conference,mul_zero,zero_add,mul_one,char_sum_translate odd17]
    simp [Matrix.ofNat_apply]
  · rename_i a b
    simp only [conference,one_mul]
    by_cases h : a=b
    · subst b; rw [char_sq_sum]; simp [F17,Matrix.ofNat_apply]
    · rw [char_corr odd17 h]; simp [h,Matrix.ofNat_apply]

@[expose] public def table36 : Matrix (CIdx ⊕ CIdx) (CIdx ⊕ CIdx) ℤ :=
  fromBlocks (conference+1) (conference-1) (conference-1) (-conference-1)

private theorem signs (i j : CIdx) :
    ((conference+1) i j=1 ∨ (conference+1) i j = -1) ∧
    ((conference-1) i j=1 ∨ (conference-1) i j = -1) ∧
    ((-conference-1) i j=1 ∨ (-conference-1) i j = -1) := by
  by_cases h : i=j
  · subst j; simp [conference_diag]
  · rcases conference_sign_off i j h with hh|hh <;> simp [h,hh]

public theorem table36_sign (i j : CIdx ⊕ CIdx) : table36 i j = 1 ∨ table36 i j = -1 := by
  cases i with
  | inl a => cases j with
    | inl b => exact (signs a b).1
    | inr b => exact (signs a b).2.1
  | inr a => cases j with
    | inl b => exact (signs a b).2.1
    | inr b => exact (signs a b).2.2

public theorem table36_orthogonal : table36ᵀ*table36 = (36:ℤ) • 1 := by
  have htop : (conference+1)*(conference+1)+(conference-1)*(conference-1)=36 := by
    calc _ = conference*conference + conference*conference + (1+1) := by noncomm_ring
         _ = _ := by rw [conference_sq]; norm_num
  have hbot : (conference-1)*(conference-1)+(-conference-1)*(-conference-1)=36 := by
    calc _ = conference*conference + conference*conference + (1+1) := by noncomm_ring
         _ = _ := by rw [conference_sq]; norm_num
  have hu : (conference+1)*(conference-1)+(conference-1)*(-conference-1)=0 := by noncomm_ring
  have hl : (conference-1)*(conference+1)+(-conference-1)*(conference-1)=0 := by noncomm_ring
  simp only [table36,Matrix.fromBlocks_transpose,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_neg,Matrix.transpose_one,conference_symm,Matrix.fromBlocks_multiply,htop,hbot,hu,hl]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.fromBlocks,Matrix.ofNat_apply]

public theorem available_36 : Available 36 :=
  available_of_sign_orth (by simp [CIdx,F17]) table36 (Sum.inl none) table36_sign (by
    simpa [CIdx,F17] using table36_orthogonal)

end
end Patience.Orders
