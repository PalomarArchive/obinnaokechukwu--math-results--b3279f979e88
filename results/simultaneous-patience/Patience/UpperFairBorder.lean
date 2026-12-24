module
public import Patience.UpperFairCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The singular border and its sign flips -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair
variable {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}

@[expose] public def bordered (S : SplitCore α q) : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ :=
  fromBlocks S.A (Matrix.of (fun i _ => -(S.A *ᵥ S.y) i))
    (Matrix.of (fun _ j => -(S.x ᵥ* S.A) j)) 0

private theorem right_main (S : SplitCore α q) (z : α ⊕ Unit → ℝ) (i : α) :
    (bordered S *ᵥ z) (.inl i)=(S.A *ᵥ (z ∘ Sum.inl)) i-z (.inr ())*(S.A *ᵥ S.y) i := by
  simp [bordered,mulVec,dotProduct,Fintype.sum_sum_type,sub_eq_add_neg,mul_comm]
private theorem left_main (S : SplitCore α q) (z : α ⊕ Unit → ℝ) (i : α) :
    (z ᵥ* bordered S) (.inl i)=((z ∘ Sum.inl) ᵥ* S.A) i-z (.inr ())*(S.x ᵥ* S.A) i := by
  simp [bordered,vecMul,dotProduct,Fintype.sum_sum_type,sub_eq_add_neg]

public theorem bordered_right (S : SplitCore α q) : bordered S *ᵥ (Sum.elim S.y (fun _ => 1))=0 := by
  funext i; cases i with
  | inl i => rw [right_main]; simp [Function.comp_def]
  | inr i =>
    change (∑ j,bordered S (.inr i) j*Sum.elim S.y (fun _ => 1) j)=0
    simpa [bordered,Fintype.sum_sum_type,Finset.sum_neg_distrib,dotProduct] using S.cut

public theorem bordered_left (S : SplitCore α q) : (Sum.elim S.x (fun _ => 1)) ᵥ* bordered S=0 := by
  funext i; cases i with
  | inl i => rw [left_main]; simp [Function.comp_def]
  | inr i =>
    have h : S.x ⬝ᵥ (S.A *ᵥ S.y)=0 := by rw [dotProduct_mulVec,S.cut]
    change (∑ j,Sum.elim S.x (fun _ => 1) j*bordered S j (.inr i))=0
    simpa [bordered,Fintype.sum_sum_type,Finset.sum_neg_distrib,dotProduct] using h

public theorem bordered_rker (S : SplitCore α q) (z : α ⊕ Unit → ℝ) (hz : bordered S *ᵥ z=0) :
    z=z (.inr ()) • Sum.elim S.y (fun _ => 1) := by
  have h : S.A *ᵥ (z ∘ Sum.inl)=S.A *ᵥ (z (.inr ()) • S.y) := by
    rw [mulVec_smul]; funext i
    exact sub_eq_zero.mp ((right_main S z i).symm.trans (congrFun hz (.inl i)))
  have h' := mulVec_injective_iff_isUnit.mpr S.unit h
  funext i; cases i with
  | inl i => exact congrFun h' i
  | inr i => simp

public theorem bordered_lker (S : SplitCore α q) (z : α ⊕ Unit → ℝ) (hz : z ᵥ* bordered S=0) :
    z=z (.inr ()) • Sum.elim S.x (fun _ => 1) := by
  have h : (z ∘ Sum.inl) ᵥ* S.A=(z (.inr ()) • S.x) ᵥ* S.A := by
    rw [smul_vecMul]; funext i
    exact sub_eq_zero.mp ((left_main S z i).symm.trans (congrFun hz (.inl i)))
  have h' := vecMul_injective_iff_isUnit.mpr S.unit h
  funext i; cases i with
  | inl i => exact congrFun h' i
  | inr i => simp

public theorem bordered_grid (S : SplitCore α q) (hq : 0<q) (i j) :
    ∃ z : ℤ,bordered S i j=z ∧ |z|≤q := by
  have tr (a : ℝ) (h : a=0 ∨ a=1 ∨ a= -1) : ∃ z : ℤ,-a=z ∧ |z|≤q := by
    rcases h with h|h|h
    · exact ⟨0,by simp [h],by simp⟩
    · exact ⟨-1,by simp [h],by simpa using (show (1:ℤ)≤q by exact_mod_cast hq)⟩
    · exact ⟨1,by simp [h],by simpa using (show (1:ℤ)≤q by exact_mod_cast hq)⟩
  cases i with
  | inl i => cases j with
             | inl j => exact S.grid i j
             | inr _ => exact tr _ (S.cgrid i)
  | inr _ => cases j with
             | inl j => exact tr _ (S.dgrid j)
             | inr _ => exact ⟨0,by simp [bordered],by simp⟩

end Patience.Fair
