module
public import Patience.PrimitiveLastVolumeFrame
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # A determinant certificate stacked from successive unit normal rows -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive

public theorem last_stack_det {h s t : ℕ} (e : Fin s ⊕ Fin t ≃ Fin h)
    (A : Matrix (Fin h) (Fin h) ℝ) (P : Matrix (Fin s) (Fin h) ℝ)
    (W : Matrix (Fin t) (Fin h) ℝ)
    (hp : ∀ i,∑ l,P i l^2≤1) (hw : ∀ i,∑ l,W i l^2≤1)
    (h0 : ∀ i j,W.row i ⬝ᵥ A.col (e (.inl j))=0)
    (ht : ∀ i j : Fin t, j < i → W.row i ⬝ᵥ A.col (e (.inr j))=0)
    {δ : ℝ} (hδ : 0≤δ) (hdiag : ∀ i,δ≤W.row i ⬝ᵥ A.col (e (.inr i))) :
    |(P*(A.submatrix id (e ∘ Sum.inl))).det| * δ^t ≤ |A.det| := by
  classical
  let Q : Matrix (Fin h) (Fin h) ℝ := (P.fromRows W).submatrix e.symm id
  let C := (Q*A).submatrix e e
  let D := W*(A.submatrix id (e ∘ Sum.inr))
  have he (i j) : C i j=(P.fromRows W).row i ⬝ᵥ A.col (e j) := by
    change (Q*A) (e i) (e j)=_
    rw [Matrix.mul_apply]; simp only [Q,Matrix.submatrix_apply,e.symm_apply_apply,id_eq]; rfl
  have ht' : D.IsUpperTriangular := fun i j hij => ht i j hij
  have hC : C=fromBlocks (P*(A.submatrix id (e ∘ Sum.inl))) (P*(A.submatrix id (e ∘ Sum.inr))) 0 D := by
    ext i j; rw [he]; cases i with
    | inl i => cases j <;> rfl
    | inr i => cases j with
      | inl j => exact h0 i j
      | inr j => rfl
  have hdet : C.det=Q.det*A.det := by rw [show C=(Q*A).submatrix e e from rfl,det_submatrix_equiv_self,det_mul]
  have hn (i : Fin h) : ∑ j,(Qᵀ j i)^2≤1 := by
    obtain ⟨u,rfl⟩ := e.surjective i; cases u with
    | inl i => simpa [Q] using hp i
    | inr i => simpa [Q] using hw i
  have hQ : |Q.det|≤1 := by
    rw [← det_transpose]
    refine (Upper.abs_det_le_col_lengths Qᵀ).trans ?_
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (f:=fun i => Real.sqrt (∑ j,Qᵀ j i^2)) (g:=fun _ => (1:ℝ))
        (fun _ _ => Real.sqrt_nonneg _) (fun i _ => Real.sqrt_le_one.mpr (hn i)))
  have hpos (i) : 0≤D i i := hδ.trans (hdiag i)
  have hdiag' (i : Fin t) : δ ≤ D i i := hdiag i
  have hD : δ^t≤|D.det| := by
    rw [det_of_isUpperTriangular ht',abs_of_nonneg (Finset.prod_nonneg fun i _ => hpos i)]
    simpa using Finset.prod_le_prod₀ (fun (_ : Fin t) (_ : _ ∈ Finset.univ) => hδ) (fun i _ => hdiag' i)
  rw [hC,det_fromBlocks_zero₂₁] at hdet
  calc _ ≤ |(P*(A.submatrix id (e ∘ Sum.inl))).det| * |D.det| :=
              mul_le_mul_of_nonneg_left hD (abs_nonneg _)
       _ = |Q.det| * |A.det| := by simpa only [abs_mul] using congrArg abs hdet
       _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hQ
end Patience.Primitive
