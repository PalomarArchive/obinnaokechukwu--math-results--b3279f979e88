module
public import OrdinalGraphEmbeddings.CutNecessity
public import OrdinalGraphEmbeddings.FullCuts
import all OrdinalGraphEmbeddings.CutNecessity
import all OrdinalGraphEmbeddings.FiniteCuts
import all OrdinalGraphEmbeddings.MarkedFibres

/-! # The finite full-cut table is a marked-fibre condition -/

public section

namespace OrdinalGraphEmbeddings

private theorem hostCut_encoding_of_pullback {k n : ℕ}
    {φ : Fin (n + 1) → Fin (k + 1)} (hφ : Function.Surjective φ)
    {P : Finset (Fin (k + 1))} (hP : P.Nonempty) (hmark : φ (Fin.last n) ∉ P)
    (E : CoordinateCut (n + 1))
    (hE : E.val = {coordinatePreimage φ P, (coordinatePreimage φ P)ᶜ}) :
    coordinateCutEquivNonempty n (Fin.last n) E =
      ⟨unmarkedPullback φ P, unmarkedPullback_nonempty hφ hP hmark⟩ := by
  classical
  have hQ : (coordinatePreimage φ P).Nonempty := by
    rw [coordinatePreimage_eq_unmarkedPullback_map φ P hmark]
    exact (unmarkedPullback_nonempty hφ hP hmark).map
  have avoid : Fin.last n ∉ coordinatePreimage φ P := by
    simpa [coordinatePreimage] using hmark
  have hQc : (coordinatePreimage φ P)ᶜ.Nonempty :=
    ⟨Fin.last n, Finset.mem_compl.mpr avoid⟩
  have heq : E = coordinateCutOfSide (coordinatePreimage φ P) hQ hQc :=
    Subtype.ext hE
  apply Subtype.ext
  rw [heq, coordinateCutEquivNonempty_ofSide _ _ hQ hQc avoid]
  ext i
  simp [coordinatePreimage, unmarkedPullback, Fin.succAbove_last]

/-- Deleting the marked host coordinate converts every proper full cut into a nonempty subset. -/
theorem fullCutTableCondition_iff_markedFiberProperty (k q n : ℕ)
    (hk : 0 < k) (hq : 0 < q) :
    CutTableCondition (fullCoordinateCuts (k + 1)) (fullCoordinateCuts (n + 1)) (Fin q) 1 ↔
      MarkedFiberProperty k q n := by
  classical
  have hr : 2 ≤ k + 1 := by omega
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let code := coordinateCutEquivNonempty n (Fin.last n)
  constructor
  · intro table color
    let tableColor (D : {D // D ∈ fullCoordinateCuts (n + 1)}) : Fin q :=
      color (code D.val)
    obtain ⟨φ, admissible, palette, hsmall, hpalette⟩ := table tableColor
    have onto := (fullCut_admissible_iff_surjective hr φ).mp admissible
    obtain ⟨common, contained⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
    refine ⟨φ, onto, common, ?_⟩
    intro P hP hmark
    have hPc : Pᶜ.Nonempty := ⟨φ (Fin.last n), Finset.mem_compl.mpr hmark⟩
    let D := coordinateCutOfSide P hP hPc
    obtain ⟨E, hE, hPull⟩ := admissible D (mem_fullCoordinateCuts D)
    have pair : E.val = {coordinatePreimage φ P, (coordinatePreimage φ P)ᶜ} :=
      hPull.trans (coordinateCutPullback_ofSide φ P hP hPc)
    have agrees := Finset.mem_singleton.mp
      (contained (hpalette ⟨D, mem_fullCoordinateCuts D⟩ ⟨E, hE⟩ hPull))
    change color (code E) = common at agrees
    rw [show code E = _ from hostCut_encoding_of_pullback onto hP hmark E pair] at agrees
    exact agrees
  · intro fibre color
    let subsetsColor (U : NonemptySubsets n) : Fin q :=
      color ⟨code.symm U, mem_fullCoordinateCuts (code.symm U)⟩
    obtain ⟨φ, onto, common, agrees⟩ := fibre subsetsColor
    have admissible := (fullCut_admissible_iff_surjective hr φ).mpr onto
    refine ⟨φ, admissible, {common}, by simp, ?_⟩
    intro D E hE
    obtain ⟨P, hP, hmark, hD⟩ :=
      (coordinateCut_exists_unique_avoids D.val (φ (Fin.last n))).exists
    have hPc : Pᶜ.Nonempty := ⟨φ (Fin.last n), Finset.mem_compl.mpr hmark⟩
    have hcut : D.val = coordinateCutOfSide P hP hPc := Subtype.ext hD
    have pair : E.val.val = {coordinatePreimage φ P, (coordinatePreimage φ P)ᶜ} :=
      hE.trans (hcut.symm ▸ coordinateCutPullback_ofSide φ P hP hPc)
    let U : NonemptySubsets n :=
      ⟨unmarkedPullback φ P, unmarkedPullback_nonempty onto hP hmark⟩
    have hu : code E.val = U := hostCut_encoding_of_pullback onto hP hmark E.val pair
    have hback : code.symm U = E.val := by
      rw [← hu, Equiv.symm_apply_apply]
    have hColorArg : (⟨code.symm U, mem_fullCoordinateCuts (code.symm U)⟩ :
        {D // D ∈ fullCoordinateCuts (n + 1)}) = E := Subtype.ext hback
    have hC := agrees P hP hmark
    change color ⟨code.symm U, mem_fullCoordinateCuts (code.symm U)⟩ = common at hC
    rw [hColorArg] at hC
    exact Finset.mem_singleton.mpr hC

/-- This is a finite table threshold, not existence of a forcing ordinal graph host. -/
theorem fullCutTableCondition_iff_finiteUnionsNumber_le (k q n : ℕ)
    (hk : 0 < k) (hq : 0 < q) :
    CutTableCondition (fullCoordinateCuts (k + 1)) (fullCoordinateCuts (n + 1)) (Fin q) 1 ↔
      finiteUnionsNumber k q hk hq ≤ n := by
  exact (fullCutTableCondition_iff_markedFiberProperty k q n hk hq).trans
    ((markedFiberProperty_iff_finiteUnionsProperty k q n).trans
      (finiteUnionsProperty_iff k q n hk hq))

end OrdinalGraphEmbeddings
