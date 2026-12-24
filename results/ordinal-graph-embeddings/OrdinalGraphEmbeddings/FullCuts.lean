module
public import OrdinalGraphEmbeddings.FiniteCuts
public import OrdinalGraphEmbeddings.MarkedFibres
import all OrdinalGraphEmbeddings.FiniteCuts
import all OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.AlternatingWalk
import all OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.MarkedFibres

/-! # Full cut families and marked representatives -/

public section
open scoped Ordinal
universe u

namespace OrdinalGraphEmbeddings

/-- The full family of genuine unordered coordinate cuts. -/
@[expose] noncomputable def fullCoordinateCuts (r : ℕ) : CutFamily r := by
  classical
  letI := Fintype.ofFinite (CoordinateCut r)
  exact Finset.univ

theorem mem_fullCoordinateCuts {r : ℕ} (D : CoordinateCut r) :
    D ∈ fullCoordinateCuts r := by
  classical
  simp [fullCoordinateCuts]

theorem fullCoordinateCuts_nonempty {r : ℕ} (hr : 2 ≤ r) :
    (fullCoordinateCuts r).Nonempty := by
  classical
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  let i : Fin r := ⟨0, by omega⟩
  obtain ⟨j, hji⟩ := exists_ne i
  let D := coordinateCutOfSide {i} (by simp) ⟨j, by simpa using hji⟩
  exact ⟨D, mem_fullCoordinateCuts D⟩

/-- For full families all singleton cuts survive. This is exactly surjectivity. -/
theorem fullCut_admissible_iff_surjective {r s : ℕ} (hr : 2 ≤ r)
    (φ : Fin s → Fin r) :
    CutAdmissible (fullCoordinateCuts r) (fullCoordinateCuts s) φ ↔ Function.Surjective φ := by
  classical
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  constructor
  · intro h p
    obtain ⟨q,hqp⟩ := exists_ne p
    have hP : ({p} : Finset (Fin r)).Nonempty := by simp
    have hPc : ({p} : Finset (Fin r))ᶜ.Nonempty := ⟨q, by simpa using hqp⟩
    let D := coordinateCutOfSide {p} hP hPc
    obtain ⟨E,_,hE⟩ := h D (mem_fullCoordinateCuts D)
    have hmem : coordinatePreimage φ {p} ∈ E.val := by
      rw [hE, show coordinateCutPullback φ D = _ from coordinateCutPullback_ofSide φ {p} hP hPc]
      exact Finset.mem_insert_self _ _
    obtain ⟨B,hB,hBc,hVal⟩ := E.property
    rw [hVal] at hmem
    have hNonempty : (coordinatePreimage φ {p}).Nonempty := by
      rcases Finset.mem_insert.mp hmem with he | he
      · exact he.symm ▸ hB
      · have he' := Finset.mem_singleton.mp he
        exact he'.symm ▸ hBc
    obtain ⟨i,hi⟩ := hNonempty
    exact ⟨i, Finset.mem_singleton.mp (Finset.mem_filter.mp hi).2⟩
  · intro h D _
    obtain ⟨P,hP,hPc,hVal⟩ := D.property
    have hD : D = coordinateCutOfSide P hP hPc := Subtype.ext hVal
    rw [hD]
    have preimageNonempty (Q : Finset (Fin r)) (hQ : Q.Nonempty) :
        (coordinatePreimage φ Q).Nonempty := by
      obtain ⟨y,hy⟩ := hQ
      obtain ⟨x,hx⟩ := h y
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm ▸ hy⟩⟩
    have hPre := preimageNonempty P hP
    have hPreC : (coordinatePreimage φ P)ᶜ.Nonempty :=
      coordinatePreimage_compl φ P ▸ preimageNonempty Pᶜ hPc
    let E := coordinateCutOfSide (coordinatePreimage φ P) hPre hPreC
    exact ⟨E,mem_fullCoordinateCuts E,(coordinateCutPullback_ofSide φ P hP hPc).symm⟩

private noncomputable def avoidingCutSide {r : ℕ} (D : CoordinateCut r) (mark : Fin r) :
    Finset (Fin r) :=
  Classical.choose (coordinateCut_exists_unique_avoids D mark).exists

private theorem avoidingCutSide_spec {r : ℕ} (D : CoordinateCut r) (mark : Fin r) :
    (avoidingCutSide D mark).Nonempty ∧ mark ∉ avoidingCutSide D mark ∧
      D.val = {avoidingCutSide D mark, (avoidingCutSide D mark)ᶜ} :=
  Classical.choose_spec (coordinateCut_exists_unique_avoids D mark).exists

private theorem avoidingCutSide_eq_of_side {r : ℕ} (D : CoordinateCut r) (mark : Fin r)
    (P : Finset (Fin r)) (hP : P.Nonempty) (hmark : mark ∉ P) (hD : D.val = {P,Pᶜ}) :
    avoidingCutSide D mark = P :=
  (coordinateCut_exists_unique_avoids D mark).unique (avoidingCutSide_spec D mark) ⟨hP,hmark,hD⟩

private noncomputable def encodeAvoiding {n : ℕ} (mark : Fin (n+1))
    (D : CoordinateCut (n+1)) : NonemptySubsets n := by
  classical
  refine ⟨Finset.univ.filter (fun i => mark.succAbove i ∈ avoidingCutSide D mark),?_⟩
  obtain ⟨x,hx⟩ := (avoidingCutSide_spec D mark).1
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (show x ≠ mark from fun h => (avoidingCutSide_spec D mark).2.1 (h ▸ hx))
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hx⟩⟩

private def decodeAvoiding {n : ℕ} (mark : Fin (n+1))
    (B : NonemptySubsets n) : CoordinateCut (n+1) :=
  coordinateCutOfSide (B.val.map mark.succAboveEmb) B.property.map
    ⟨mark,Finset.mem_compl.mpr (by
      rintro hm
      obtain ⟨i,_,h⟩ := Finset.mem_map.mp hm
      exact Fin.succAbove_ne mark i h)⟩

private theorem encodeAvoiding_map {n : ℕ} (mark : Fin (n+1)) (D : CoordinateCut (n+1)) :
    (encodeAvoiding mark D).val.map mark.succAboveEmb = avoidingCutSide D mark := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    exact he ▸ (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq
      (show x ≠ mark from fun he => (avoidingCutSide_spec D mark).2.1 (he ▸ hx))
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hx⟩,hi⟩

private theorem decodeAvoiding_side {n : ℕ} (mark : Fin (n+1)) (B : NonemptySubsets n) :
    avoidingCutSide (decodeAvoiding mark B) mark = B.val.map mark.succAboveEmb := by
  apply avoidingCutSide_eq_of_side
  · exact B.property.map
  · rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact Fin.succAbove_ne mark i hi
  · rfl

/-- A genuine cut is uniquely determined by the nonempty side avoiding the marked point. -/
noncomputable def coordinateCutEquivNonempty (n : ℕ) (mark : Fin (n+1)) :
    CoordinateCut (n+1) ≃ NonemptySubsets n := by
  classical
  refine ⟨encodeAvoiding mark,decodeAvoiding mark,?_,?_⟩
  · intro D
    apply Subtype.ext
    change {(encodeAvoiding mark D).val.map mark.succAboveEmb,
      ((encodeAvoiding mark D).val.map mark.succAboveEmb)ᶜ} = D.val
    rw [encodeAvoiding_map]
    exact (avoidingCutSide_spec D mark).2.2.symm
  · intro B
    apply Subtype.ext
    ext i
    change (i ∈ Finset.univ.filter
      (fun j : Fin n => mark.succAbove j ∈ avoidingCutSide (decodeAvoiding mark B) mark)) ↔ i ∈ B.val
    rw [decodeAvoiding_side]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
      have he := Fin.succAbove_right_injective hji
      exact he ▸ hj
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩

/-- Encoding a side that already avoids the mark just removes the marked coordinate. -/
theorem coordinateCutEquivNonempty_ofSide {n : ℕ} (mark : Fin (n+1))
    (P : Finset (Fin (n+1))) (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) (hmark : mark ∉ P) :
    (coordinateCutEquivNonempty n mark (coordinateCutOfSide P hP hPc)).val =
      Finset.univ.filter (fun i : Fin n => mark.succAbove i ∈ P) := by
  classical
  change (Finset.univ.filter (fun i : Fin n =>
    mark.succAbove i ∈ avoidingCutSide (coordinateCutOfSide P hP hPc) mark)) = _
  rw [avoidingCutSide_eq_of_side _ mark P hP hmark rfl]

/-- The last-point cut encoding identifies a surviving pullback with precisely the marked fibre side. -/
theorem coordinatePreimage_eq_unmarkedPullback_map {n k : ℕ} (φ : Fin (n+1) → Fin (k+1))
    (P : Finset (Fin (k+1))) (hmark : φ (Fin.last n) ∉ P) :
    coordinatePreimage φ P = (unmarkedPullback φ P).map Fin.castSuccEmb := by
  classical
  ext x
  constructor
  · intro hx
    have hxp := (Finset.mem_filter.mp hx).2
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (show x ≠ Fin.last n from fun h => hmark (h ▸ hxp))
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxp⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

private theorem fullCutsComparisonSide_mem {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) (i : Fin r) :
    i ∈ comparisonSide orders x y ↔ orders i x y := by
  classical
  unfold comparisonSide
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- The actual separated graph on naturals weakly embeds in the full ordinal product. -/
noncomputable def separatedCutNat_weakEmbedding_product {r : ℕ} {α : Ordinal.{u}}
    (hr : 1 ≤ r) (hα : Ordinal.omega0 ≤ α) (A : CutFamily r) :
    WeakEmbedding (separatedCutGraph (X := ℕ) hr A) (ordinalProductGraph r α) := by
  classical
  let f : separatedCutGraph (X := ℕ) hr A →g ordinalProductGraph r α :=
    ⟨natTupleToOrdinal hα, by
      intro x y h
      obtain ⟨_,D,_,hD⟩ := h
      obtain ⟨P,hP,hPc,hVal⟩ := D.property
      let X := comparisonSide (fun (i : Fin r) (a b : IncreasingTuple ℕ r) => a i < b i) x y
      let Y := comparisonSide (fun (i : Fin r) (a b : IncreasingTuple ℕ r) => a i < b i) y x
      have hCuts : ({X,Y} : Finset (Finset (Fin r))) = {P,Pᶜ} := hD.symm.trans hVal
      have hxMem : X ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) :=
        hCuts ▸ (Finset.mem_insert_self X {Y})
      have hyMem : Y ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) :=
        hCuts ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
      have both (S : Finset (Fin r)) (hS : S ∈ ({P,Pᶜ} : Finset (Finset (Fin r)))) :
          S.Nonempty := by
        rcases Finset.mem_insert.mp hS with hEq | hEq
        · exact hEq.symm ▸ hP
        · exact (Finset.mem_singleton.mp hEq).symm ▸ hPc
      obtain ⟨i,hi⟩ := both X hxMem
      obtain ⟨j,hj⟩ := both Y hyMem
      refine ⟨i,j,?_ ,?_⟩
      · change (x i : Ordinal.{u}) < (y i : Ordinal.{u})
        exact_mod_cast (fullCutsComparisonSide_mem
          (fun (k : Fin r) (a b : IncreasingTuple ℕ r) => a k < b k) x y i).mp hi
      · change (y j : Ordinal.{u}) < (x j : Ordinal.{u})
        exact_mod_cast (fullCutsComparisonSide_mem
          (fun (k : Fin r) (a b : IncreasingTuple ℕ r) => a k < b k) y x j).mp hj⟩
  refine ⟨f,?_⟩
  intro x y h
  ext i
  have hi := congrArg (fun z : ProductVertex r α => (z i).val) h
  change (x i : Ordinal.{u}) = (y i : Ordinal.{u}) at hi
  exact_mod_cast hi

end OrdinalGraphEmbeddings
