module
public import OrdinalGraphEmbeddings.PaletteRamsey
import all OrdinalGraphEmbeddings.PaletteRamsey
import Mathlib.Tactic.FinCases

/-! # Concrete example in the fixed-family palette proposition -/

public section
namespace OrdinalGraphEmbeddings

@[expose] def C₁ : CoordinateCut 4 :=
  coordinateCutOfSide {0} (by decide) (by decide)
@[expose] def C₂ : CoordinateCut 4 :=
  coordinateCutOfSide {1} (by decide) (by decide)
@[expose] def C₃ : CoordinateCut 4 :=
  coordinateCutOfSide {2} (by decide) (by decide)
@[expose] def C₄ : CoordinateCut 4 :=
  coordinateCutOfSide {0,3} (by decide) (by decide)

/-- The four-cut family printed after the fixed-family proposition. -/
def fourCutExample : CutFamily 4 := {C₁,C₂,C₃,C₄}

theorem fourCutExample_card : fourCutExample.card = 4 := by decide

private def mergeFourth (x : Fin 4) : Fin 4 := if x = 3 then 0 else x

private theorem mergeFourth_admissible : CutAdmissible fourCutExample fourCutExample mergeFourth := by
  classical
  intro D hD
  have h₁ : coordinateCutPullback mergeFourth C₁ = C₄.val := by decide
  have h₂ : coordinateCutPullback mergeFourth C₂ = C₂.val := by decide
  have h₃ : coordinateCutPullback mergeFourth C₃ = C₃.val := by decide
  have h₄ : coordinateCutPullback mergeFourth C₄ = C₄.val := by decide
  simp only [fourCutExample,Finset.mem_insert,Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact ⟨C₄,by decide,h₁.symm⟩
  · exact ⟨C₂,by decide,h₂.symm⟩
  · exact ⟨C₃,by decide,h₃.symm⟩
  · exact ⟨C₄,by decide,h₄.symm⟩

private theorem image_val_card {r : ℕ} (A : CutFamily r) (φ : Fin r → Fin r)
    (hφ : CutAdmissible A A φ) :
    (selfCutImage A φ hφ).card = (A.image (coordinateCutPullback φ)).card := by
  classical
  let f (D : {D // D ∈ A}) := D.val.val
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext D
  simp only [selfCutImage,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨E,rfl⟩,rfl⟩
    exact ⟨E.val,E.property,(cutPullbackMap_val φ hφ E).symm⟩
  · rintro ⟨E,hE,rfl⟩
    exact ⟨cutPullbackMap φ hφ ⟨E,hE⟩,⟨⟨E,hE⟩,rfl⟩,cutPullbackMap_val φ hφ ⟨E,hE⟩⟩

/-- Explicit lower bound: every admissible map hits 0,1,2 and therefore their
three singleton pullbacks are distinct. -/
private theorem example_image_card_lower (φ : Fin 4 → Fin 4)
    (hφ : CutAdmissible fourCutExample fourCutExample φ) :
    3 ≤ (fourCutExample.image (coordinateCutPullback φ)).card := by
  classical
  let P (i : Fin 3) : Finset (Fin 4) := coordinatePreimage φ {i.castSucc}
  have identity (i : Fin 3) :
      coordinateCutPullback φ (coordinateCutOfSide {i.castSucc} (by simp)
        (by exact ⟨Fin.last 3,Finset.mem_compl.mpr (fun h => Fin.castSucc_ne_last i (Finset.mem_singleton.mp h).symm)⟩)) =
        {P i,(P i)ᶜ} := coordinateCutPullback_ofSide _ _ _ _
  have inFamily (i : Fin 3) :
      coordinateCutOfSide {i.castSucc} (by simp)
        (by exact ⟨Fin.last 3,Finset.mem_compl.mpr (fun h => Fin.castSucc_ne_last i (Finset.mem_singleton.mp h).symm)⟩)
        ∈ fourCutExample := by
    fin_cases i <;> decide
  have pn (i : Fin 3) : (P i).Nonempty := by
    obtain ⟨E,_,he⟩ := hφ _ (inFamily i)
    rw [identity] at he
    have hmem : P i ∈ E.val := he.symm ▸ Finset.mem_insert_self _ _
    obtain ⟨S,hS,hSc,hES⟩ := E.property
    rw [hES] at hmem
    rcases Finset.mem_insert.mp hmem with hh | hh
    · exact hh.symm ▸ hS
    · exact (Finset.mem_singleton.mp hh).symm ▸ hSc
  have disjoint (i j : Fin 3) (hij : i ≠ j) : Disjoint (P i) (P j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hi : φ x = i.castSucc := by simpa [P,coordinatePreimage] using hx
    have hj : φ x = j.castSucc := by simpa [P,coordinatePreimage] using hy
    exact hij (Fin.castSucc_injective _ (hi.symm.trans hj))
  let B (i : Fin 3) : Finset (Finset (Fin 4)) := {P i,(P i)ᶜ}
  have hinj : Function.Injective B := by
    intro i j hij
    by_contra hne
    have hmem : P i ∈ B j := hij ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with he | he
    · obtain ⟨x,hx⟩ := pn i
      exact Finset.disjoint_left.mp (disjoint i j hne) hx (he ▸ hx)
    · have he' : P i = (P j)ᶜ := Finset.mem_singleton.mp he
      have hthird : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> decide
      obtain ⟨k,hki,hkj⟩ := hthird
      obtain ⟨x,hx⟩ := pn k
      have hnoti : x ∉ P i := fun hh => Finset.disjoint_left.mp (disjoint k i hki) hx hh
      have hnotj : x ∉ P j := fun hh => Finset.disjoint_left.mp (disjoint k j hkj) hx hh
      exact hnoti (he'.symm ▸ Finset.mem_compl.mpr hnotj)
  have hsub : Finset.univ.image B ⊆ fourCutExample.image (coordinateCutPullback φ) := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image.mpr ⟨_,inFamily i,identity i⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] at hcard
  exact hcard

theorem fourCutExample_minimum : selfCutMinimum fourCutExample = 3 := by
  classical
  obtain ⟨φ,hφ,hmin⟩ := selfCutMinimum_exists fourCutExample
  have hlo := example_image_card_lower φ hφ
  rw [← image_val_card fourCutExample φ hφ,hmin] at hlo
  have hhi := selfCutMinimum_le fourCutExample mergeFourth mergeFourth_admissible
  rw [image_val_card] at hhi
  have he : (fourCutExample.image (coordinateCutPullback mergeFourth)).card = 3 := by decide
  omega

end OrdinalGraphEmbeddings
