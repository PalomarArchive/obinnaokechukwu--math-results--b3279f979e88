module
public import Patience.UpperFairTransport
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Pair and triple fillers of zero cut coupling -/
open Matrix
open scoped Matrix BigOperators ENNReal
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {q : ℕ}

@[expose] public noncomputable def sumCore (S : SplitCore α q) (T : SplitCore β q) : SplitCore (α⊕β) q where
  A := fromBlocks S.A 0 0 T.A
  unit := isUnit_fromBlocks_zero₂₁.mpr ⟨S.unit,T.unit⟩
  grid := by
    intro i j; cases i with
    | inl i => cases j with
      | inl j => exact S.grid i j
      | inr j => exact ⟨0,by simp,by simp⟩
    | inr i => cases j with
      | inl j => exact ⟨0,by simp,by simp⟩
      | inr j => exact T.grid i j
  x := Sum.elim S.x T.x
  y := Sum.elim S.y T.y
  xnz := by rintro (i|i); exact S.xnz _; exact T.xnz _
  ynz := by rintro (i|i); exact S.ynz _; exact T.ynz _
  cgrid := by
    intro i; cases i with
    | inl i => simpa [fromBlocks_mulVec] using S.cgrid i
    | inr i => simpa [fromBlocks_mulVec] using T.cgrid i
  dgrid := by
    intro i; cases i with
    | inl i => simpa [vecMul_fromBlocks] using S.dgrid i
    | inr i => simpa [vecMul_fromBlocks] using T.dgrid i
  cut := by simp [vecMul_fromBlocks,sumElim_dotProduct_sumElim,S.cut,T.cut]

@[expose] public noncomputable def pairCore (hq : 0<q) : SplitCore (Fin 2) q where
  A := 1
  unit := isUnit_one
  grid := by
    intro i j; rw [Matrix.one_apply]; split
    · exact ⟨1,by simp,by simpa using (show (1:ℤ)≤q by exact_mod_cast hq)⟩
    · exact ⟨0,by simp,by simp⟩
  x := ![1,-1]
  y := ![1,1]
  xnz := by intro i; fin_cases i <;> norm_num
  ynz := by intro i; fin_cases i <;> norm_num
  cgrid := by intro i; rw [one_mulVec]; fin_cases i <;> norm_num
  dgrid := by intro i; rw [vecMul_one]; fin_cases i <;> norm_num
  cut := by norm_num [dotProduct,Fin.sum_univ_two]

@[expose] public noncomputable def tripleCore (hq : 0<q) : SplitCore (Fin 3) q where
  A := !![1,1,0; 0,1,0; 0,0,1]
  unit := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr; norm_num [det_fin_three]
  grid := by
    intro i j
    refine ⟨(!![1,1,0; 0,1,0; 0,0,1] : Matrix (Fin 3) (Fin 3) ℤ) i j,?_,?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · have hq' : (1:ℤ)≤q := by exact_mod_cast hq
      fin_cases i <;> fin_cases j <;> norm_num <;> omega
  x := ![-1,1,1]
  y := ![1,-1,1]
  xnz := by intro i; fin_cases i <;> norm_num
  ynz := by intro i; fin_cases i <;> norm_num
  cgrid := by intro i; fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_three]
  dgrid := by intro i; fin_cases i <;> norm_num [vecMul,dotProduct,Fin.sum_univ_three]
  cut := by norm_num [vecMul,dotProduct,Fin.sum_univ_three]

/-- Every surplus ≥2, including the odd case, can be filled with genuine
integer blocks and without losing the two independently large masses. -/
public theorem filler_exists (hq : 0<q) (p : ℕ) :
    ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι), Fintype.card ι = p+2 ∧
      Nonempty (@SplitCore ι f d q) := by
  induction p using Nat.twoStepInduction with
  | zero => exact ⟨Fin 2,inferInstance,inferInstance,by simp,⟨pairCore hq⟩⟩
  | one => exact ⟨Fin 3,inferInstance,inferInstance,by simp,⟨tripleCore hq⟩⟩
  | more p ih _ =>
    obtain ⟨ι,f,d,h,⟨T⟩⟩ := ih
    exact ⟨ι ⊕ Fin 2,inferInstance,inferInstance,by simp [h],⟨sumCore T (pairCore hq)⟩⟩

public theorem padded_core_lower [Nonempty α] {n : ℕ} [NeZero n] (hq : 0<q) (S : SplitCore α q)
    (hfit : Fintype.card α+3≤n) (v : ℝ) (hx : v≤∑ i,|S.x i|) (hy : v≤∑ i,|S.y i|) :
    ENNReal.ofReal v≤F q n ∧ ENNReal.ofReal v≤R q n := by
  obtain ⟨ι,f,d,h,⟨T⟩⟩ := filler_exists hq (n-(Fintype.card α+3))
  have hn : Fintype.card (α⊕ι)+1=n := by rw [Fintype.card_sum,h]; omega
  apply core_lower_of_card hq (sumCore S T) hn v
  · simpa [sumCore,Fintype.sum_sum_type] using hx.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => abs_nonneg (T.x i))))
  · simpa [sumCore,Fintype.sum_sum_type] using hy.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => abs_nonneg (T.y i))))
end Patience.Fair
