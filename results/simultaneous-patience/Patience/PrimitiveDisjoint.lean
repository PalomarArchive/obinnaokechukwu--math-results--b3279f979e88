module
public import Patience.PrimitiveMinorBasis

/-! # Disjoint column bases from a support lower bound (§4) -/

namespace Patience.Primitive

open Matrix

/-- Deleting fewer than g columns preserves full row rank if every nonzero combination
of the rows has support of size at least g. -/
public theorem basis_avoiding {k : Type} [Field k] [DecidableEq k] {d h g : ℕ}
    (U : Matrix (Fin d) (Fin h) k)
    (hmin : ∀ v : Fin d → k, v ≠ 0 → g ≤ (Finset.univ.filter fun j => (v ᵥ* U) j ≠ 0).card)
    (T : Finset (Fin h)) (hT : T.card < g) :
    ∃ f : Fin d ↪ Fin h, (U.submatrix id f).det ≠ 0 ∧ ∀ i, f i ∉ T := by
  classical
  let J := {j : Fin h // j ∉ T}
  let A : Matrix (Fin d) J k := U.submatrix id Subtype.val
  have hinj : Function.Injective (fun x => x ᵥ* A) := by
    intro x y he
    change x ᵥ* A = y ᵥ* A at he
    by_contra hne
    let v := x-y
    have hv : v ≠ 0 := sub_ne_zero.mpr hne
    have hzero : v ᵥ* A = 0 := by rw [show v = x-y from rfl,Matrix.sub_vecMul,he,sub_self]
    have hsub : (Finset.univ.filter fun j => (v ᵥ* U) j ≠ 0) ⊆ T := by
      intro j hj
      by_contra hnot
      have h := congrFun hzero (⟨j,hnot⟩ : J)
      exact (Finset.mem_filter.mp hj).2 h
    exact (not_le_of_gt hT) ((hmin v hv).trans (Finset.card_le_card hsub))
  have hr : A.rank = d := by simpa using (Matrix.vecMul_injective_iff.mp hinj).rank_matrix
  obtain ⟨f,hf⟩ := exists_nonsingular_minor A hr
  let e : J ↪ Fin h := ⟨Subtype.val,Subtype.val_injective⟩
  exact ⟨f.trans e,hf,fun z => (f z).property⟩

/-- Greedy packing with a quantitative support budget: before the j-th choice exactly
jd coordinates have been used. The combined indexing of all the bases is injective. -/
public theorem disjoint_bases {k : Type} [Field k] [DecidableEq k] {d h g : ℕ}
    (U : Matrix (Fin d) (Fin h) k)
    (hmin : ∀ v : Fin d → k, v ≠ 0 → g ≤ (Finset.univ.filter fun j => (v ᵥ* U) j ≠ 0).card)
    (l : ℕ) (hbudget : ∀ j < l, j*d < g) :
    ∃ B : Fin l → (Fin d ↪ Fin h),
      Function.Injective (fun z : Fin l × Fin d => B z.1 z.2) ∧ ∀ j, (U.submatrix id (B j)).det ≠ 0 := by
  classical
  induction l with
  | zero =>
    exact ⟨Fin.elim0,fun z => Fin.elim0 z.1,fun j => Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨B,hB,hd⟩ := ih (fun j hj => hbudget j (by omega))
    let e : Fin l × Fin d ↪ Fin h := ⟨fun p => B p.1 p.2,hB⟩
    let T := Finset.univ.map e
    have ht : T.card < g := by simpa [T] using hbudget l (by omega)
    obtain ⟨f,hf,havoid⟩ := basis_avoiding U hmin T ht
    let B' : Fin (l+1) → (Fin d ↪ Fin h) := Fin.cons f B
    refine ⟨B',?_,?_⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero =>
          intro he
          have h : f x = f y := he
          simp [f.injective h]
        | succ b =>
          intro he
          have h : f x = e (b,y) := he
          exact (havoid x (h ▸ Finset.mem_map.mpr ⟨(b,y),Finset.mem_univ _,rfl⟩)).elim
      | succ a =>
        induction b using Fin.cases with
        | zero =>
          intro he
          have h : f y = e (a,x) := he.symm
          exact (havoid y (h ▸ Finset.mem_map.mpr ⟨(a,x),Finset.mem_univ _,rfl⟩)).elim
        | succ b =>
          intro he
          have hxy : (a,x) = (b,y) := hB he
          cases hxy; rfl
    · exact Fin.cases hf hd

end Patience.Primitive
