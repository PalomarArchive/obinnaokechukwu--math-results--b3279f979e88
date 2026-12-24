module
public import Patience.UpperFairCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The augmented tight columns of the fair payoff difference matrix -/
open Matrix Module Set Submodule
open scoped Matrix BigOperators
namespace Patience.Fair

@[expose] public def augment {α β R : Type*} [Zero R] [One R] [DecidableEq α]
    (A : Matrix α β R) : Matrix α (β ⊕ α) R :=
  Matrix.of fun i => Sum.elim (A i) (fun j => if i=j then 1 else 0)

public theorem row_augment {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α β ℝ) (x : α → ℝ) : x ᵥ* augment A = Sum.elim (x ᵥ* A) x := by
  funext s; cases s with
  | inl j => rfl
  | inr j => simp [vecMul,dotProduct,augment]

public theorem augment_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℝ) (z : β ⊕ α → ℝ) : augment A *ᵥ z =
      A *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr := by
  funext i; simp [mulVec,dotProduct,augment,Fintype.sum_sum_type]

/-- Augmented columns on which the row inequalities vanish. -/
public abbrev Tight {α β : Type*} [Fintype α] [DecidableEq α] (A : Matrix α β ℝ) (x : α → ℝ) :=
  {j : β ⊕ α // (x ᵥ* augment A) j=0}

@[expose] public def tightMatrix {α β : Type*} [Fintype α] [DecidableEq α] (A : Matrix α β ℝ) (x : α → ℝ) :
    Matrix α (Tight A x) ℝ := (augment A).submatrix id Subtype.val

public theorem left_tight {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α β ℝ) (x : α → ℝ) : x ᵥ* tightMatrix A x = 0 := funext fun j => j.property

/-- The left kernel of *all* tight columns at the row vertex is exactly the
row line: normalization removes its one free direction. -/
public theorem tight_rank {n : ℕ} {β : Type*} [Fintype β] (A : Matrix (Fin (n+1)) β ℝ)
    (x : Fin (n+1) → ℝ) (hx : x ∈ rowFace A)
    (hm : ∀ u v, IsMixed u → RowGuarantee A u v → v ≤ 0)
    (he : MidExtreme (rowFace A) x) : (tightMatrix A x).rank=n := by
  classical
  let B := tightMatrix A x
  have hx0 : x≠0 := by intro hh; have h := hx.1.2; simp [hh] at h
  have hline (z : Fin (n+1) → ℝ) (hz : z ᵥ* B=0) : z=(∑ i,z i) • x := by
    let t := ∑ i,z i
    let w := z-t • x
    have hw : ∑ i,w i=0 := by simp [w,t,← Finset.mul_sum,Finset.sum_sub_distrib,hx.1.2]
    have hzj (j : β ⊕ Fin (n+1)) (hj : (x ᵥ* augment A) j=0) : (z ᵥ* augment A) j=0 :=
      congrFun hz (⟨j,hj⟩ : Tight A x)
    have hdir := Upper.active_direction_zero A x 0 hx.1 hx.2 hm
      (fun u w hu hgu hw hgw => he u ⟨hu,hgu⟩ w ⟨hw,hgw⟩) w 0 hw (fun i hi => by
        have h := hzj (.inr i) (by simpa only [row_augment,Sum.elim_inr] using hi)
        simp only [row_augment,Sum.elim_inr] at h
        simp [w,hi,h]) (fun j hj => by
        have h := hzj (.inl j) (by simpa only [row_augment,Sum.elim_inl] using hj)
        rw [row_augment] at h; simp only [Sum.elim_inl] at h
        simp [w,sub_vecMul,smul_vecMul,hj,h])
    exact sub_eq_zero.mp hdir.1
  have hk : Bᵀ.mulVecLin.ker=ℝ ∙ x := by
    apply le_antisymm
    · intro z hz; apply mem_span_singleton.mpr
      exact ⟨_,(hline z (by simpa only [LinearMap.mem_ker,Matrix.mulVecLin_apply,mulVec_transpose] using hz)).symm⟩
    · apply span_le.mpr
      rintro _ ⟨rfl⟩
      change Bᵀ *ᵥ x=0; rw [mulVec_transpose]; exact left_tight A x
  have h := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Bᵀ.finrank_range_mulVecLin,rank_transpose,hk,finrank_span_singleton hx0] at h
  simpa [B] using h

/-- An actual feasible column gives a nonnegative relation supported on the
tight columns at *any* feasible row, with the identity slack coordinates
supplied by -Ay. This constructs, rather than assumes, the opposing kernel. -/
public theorem tight_has_relation {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℝ) (x : α → ℝ) (hx : x ∈ rowFace A)
    (y : β → ℝ) (hy : IsMixed y) (hc : ColGuarantee A y 0) [Fintype (Tight A x)] :
    ∃ b, IsMixed b ∧ tightMatrix A x *ᵥ b=0 := by
  classical
  let D := augment A
  let z : β ⊕ α → ℝ := Sum.elim y (-(A *ᵥ y))
  have hnn (j) : 0 ≤ z j := by
    cases j with
    | inl j => exact hy.1 j
    | inr i => exact neg_nonneg.mpr (hc i)
  have hDz : D *ᵥ z=0 := by rw [augment_mul]; change A *ᵥ y + -(A *ᵥ y) = 0; simp
  have ht : 0 < ∑ j,z j := by
    rw [Fintype.sum_sum_type]
    have hl : ∑ j,z (.inl j) = 1 := hy.2
    linarith only [hl,Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hnn (Sum.inr i)]
  have hsl (j) : 0 ≤ (x ᵥ* D) j := by
    rw [row_augment]; cases j with
    | inl j => exact hx.2 j
    | inr i => exact hx.1.1 i
  have hdot : ∑ j,(x ᵥ* D) j*z j=0 := by
    change (x ᵥ* D) ⬝ᵥ z=0; rw [← dotProduct_mulVec,hDz,dotProduct_zero]
  have hsup (i) (hi : (x ᵥ* D) i≠0) : z i=0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hsl j) (hnn j))).mp hdot i (Finset.mem_univ i)
    exact (mul_eq_zero.mp h).resolve_left hi
  let e : Tight A x ↪ β ⊕ α := ⟨Subtype.val,Subtype.val_injective⟩
  have hep (i) (hi : i ∉ range e) : z i=0 := hsup i fun h => hi ⟨⟨i,h⟩,rfl⟩
  have sum (f : β ⊕ α → ℝ) (hf : ∀ i,i ∉ range e → f i=0) : ∑ t,f (e t)=∑ i,f i :=
    Fintype.sum_of_injective e e.injective _ _ (fun t ht => hf t ht) (fun _ => rfl)
  let w (i : Tight A x) := z (e i)
  have hw : tightMatrix A x *ᵥ w=0 := by
    funext i
    exact (sum (fun j => D i j*z j) (fun j hj => by rw [hep j hj,mul_zero])).trans (congrFun hDz i)
  let r := (∑ j,z j)⁻¹
  refine ⟨r • w,⟨fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hnn _),?_⟩,by rw [mulVec_smul,hw,smul_zero]⟩
  change ∑ j,r*z (e j)=1; rw [← Finset.mul_sum,sum z hep]; exact inv_mul_cancel₀ ht.ne'

end Patience.Fair
