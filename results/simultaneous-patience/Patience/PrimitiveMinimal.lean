module
public import Patience.PrimitiveMinorBasis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sort

/-! # Reducing a sparse modular normal to an unordered minimal circuit -/

namespace Patience.Primitive
open Matrix

/-- Finite coordinate support of a row combination. -/
@[expose] public def rowSupport {h : ℕ} {k : Type} [Zero k] [DecidableEq k] (x : Fin h → k) : Finset (Fin h) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- Extending coefficients by zero off an unordered row set. -/
@[expose] public def supportExtension {t h : ℕ} {k : Type} [Zero k]
    (S : Finset (Fin h)) (e : Fin t ≃ S) (w : Fin t → k) : Fin h → k :=
  fun j => if hj : j ∈ S then w (e.symm ⟨j,hj⟩) else 0

@[simp] public theorem extension_at {t h : ℕ} {k : Type} [Zero k]
    (S : Finset (Fin h)) (e : Fin t ≃ S) (w : Fin t → k) (j : Fin t) :
    supportExtension S e w (e j) = w j := by simp [supportExtension]

/-- Passing from an ambient linear relation to its selected rows preserves every
sum exactly, including the case of the empty row set. -/
public theorem extension_vecMul {t h n : ℕ} {k : Type} [Field k]
    (U : Matrix (Fin h) (Fin n) k) (S : Finset (Fin h)) (e : Fin t ≃ S) (w : Fin t → k) :
    supportExtension S e w ᵥ* U = w ᵥ* (U.submatrix (fun i => (e i).val) id) := by
  classical
  funext j
  change (∑ i, supportExtension S e w i * U i j) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [supportExtension,hi]),
    ← Finset.sum_coe_sort,← e.sum_comp]
  simp [vecMul,dotProduct,Matrix.submatrix_apply]

/-- Given any sparse nonzero modular normal, find a canonical unordered support on
which the last row is redundant and the other rows are independent. In particular
one need not union over orderings of the support or over the vectors in a field. -/
public theorem minimal_sparse_normal {p h n g : ℕ} [Fact p.Prime] (U : Matrix (Fin h) (Fin n) (ZMod p))
    (x : Fin h → ZMod p) (hx : x ≠ 0) (hker : x ᵥ* U = 0) (hg : (rowSupport x).card ≤ g) :
    ∃ (S : Finset (Fin h)) (t : ℕ) (hs : S.card = t+1), t+1 ≤ g ∧
      let e := (Finset.equivFinOfCardEq hs).symm
      let A := U.submatrix (fun i => (e i).val) id
      (∃ v : Fin (t+1) → ZMod p, (∀ i, v i ≠ 0) ∧ v ᵥ* A = 0) ∧
        (A.submatrix Fin.castSucc id).rank = t := by
  classical
  let V := Finset.univ.filter (fun v : Fin h → ZMod p => v ≠ 0 ∧ v ᵥ* U = 0)
  have hv0 : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx,hker⟩
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image V (fun v => (rowSupport v).card) ⟨x,hv0⟩
  obtain ⟨hy0,hyker⟩ := (Finset.mem_filter.mp hy).2
  let S := rowSupport y
  have hn : 0 < S.card := by
    by_contra ho
    apply hy0; funext i
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    by_contra hz
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    simp [he] at hi
  obtain ⟨t,hs⟩ : ∃ t, S.card = t+1 := ⟨S.card-1,by omega⟩
  let e := (Finset.equivFinOfCardEq hs).symm
  let A := U.submatrix (fun i => (e i).val) id
  refine ⟨S,t,hs,hs ▸ (hmin x hv0).trans hg,?_,?_⟩
  · let v := fun i => y (e i).val
    have he : supportExtension S e v = y := by
      funext j; by_cases hj : j ∈ S
      · simp [supportExtension,v,hj]
      · have h0 : y j = 0 := by simpa [S,rowSupport] using hj
        simp [supportExtension,hj,h0]
    refine ⟨v,fun i => (Finset.mem_filter.mp (e i).property).2,?_⟩
    change v ᵥ* A = 0
    rw [← extension_vecMul U S e v,he,hyker]
  · let B := A.submatrix Fin.castSucc id
    have hk (w : Fin t → ZMod p) (hw : w ᵥ* B = 0) : w = 0 := by
      by_contra hw0
      let b : Fin (t+1) → ZMod p := Fin.snoc (α:=fun _ => ZMod p) w 0
      let z := supportExtension S e b
      have hzero : b ᵥ* A = 0 := by
        funext j
        change ∑ i, b i*A i j = _
        rw [Fin.sum_univ_castSucc]
        simpa [b,Matrix.vecMul,dotProduct,B] using congrFun hw j
      have hzk : z ᵥ* U = 0 := (extension_vecMul U S e b).trans hzero
      have hzn : z ≠ 0 := by
        intro hz; apply hw0; funext j
        simpa [z,b] using congrFun hz (e j.castSucc).val
      have hin : z ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzn,hzk⟩
      have ht : rowSupport z ⊆ S := by
        intro j hj
        by_contra hn
        exact (Finset.mem_filter.mp hj).2 (by simp [z,supportExtension,hn])
      have hmiss : (e (Fin.last t)).val ∉ rowSupport z := by simp [rowSupport,z,b]
      have hneq : rowSupport z ≠ S := fun eq => hmiss (by rw [eq]; exact (e (Fin.last t)).property)
      have hlt : (rowSupport z).card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hneq⟩)
      exact (not_le_of_gt hlt) (hmin z hin)
    have hi : Function.Injective (fun w => w ᵥ* B) := by
      intro a b he
      apply sub_eq_zero.mp; apply hk
      change a ᵥ* B = b ᵥ* B at he
      rw [Matrix.sub_vecMul,he,sub_self]
    change B.rank = t
    simpa only [Fintype.card_fin] using (Matrix.vecMul_injective_iff.mp hi).rank_matrix

end Patience.Primitive
