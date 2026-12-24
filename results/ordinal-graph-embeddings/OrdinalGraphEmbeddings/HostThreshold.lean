module
public import OrdinalGraphEmbeddings.FullCutClass
public import OrdinalGraphEmbeddings.FiniteCutTable
public import OrdinalGraphEmbeddings.OneCoordinateHost
import all OrdinalGraphEmbeddings.CutNecessity

/-! # Necessary host dimension for monochromatic ordinal graph copies -/

public section
open scoped Ordinal
universe u v w

namespace OrdinalGraphEmbeddings

/-- An actual forcing host must have at least one coordinate more than the finite-unions number. -/
theorem ordinalMonochromaticHost_dimension_lower (k q n : ℕ)
    (hk : 0 < k) (hq : 0 < q)
    {W : Type v} (H : SimpleGraph W) {β : Ordinal.{w}}
    (embedH : WeakEmbedding H (ordinalProductGraph (n + 1) β))
    (hForces : ∀ color : EdgeColoring H (Fin q),
      ∃ f : WeakEmbedding (ordinalProductGraph (k + 1) (Ordinal.omega0 : Ordinal.{u})) H,
        WeakCopyUsesAtMost color f 1) :
    1 + finiteUnionsNumber k q hk hq ≤ n + 1 := by
  have hGuest : 2 ≤ k + 1 := by omega
  have hω : Ordinal.omega0 ≤ (Ordinal.omega0 : Ordinal.{u}) := le_rfl
  by_cases hn : n = 0
  · subst n
    obtain ⟨f, _⟩ := hForces (fun _ ↦ ⟨0, hq⟩)
    exact (ordinalProduct_noHom_toOneCoordinateHost hGuest hω H embedH ⟨f.val⟩).elim
  · have hHost : 2 ≤ n + 1 := by omega
    have hH := inFullCutClass_of_ordinalProductHom hHost embedH.val
    have hpos : 1 ≤ k + 1 := by omega
    let U := separatedCutGraph (X := ℕ) hpos (fullCoordinateCuts (k + 1))
    let T := ordinalProductGraph (k + 1) (Ordinal.omega0 : Ordinal.{u})
    let includeU : WeakEmbedding U T :=
      separatedCutNat_weakEmbedding_product hpos hω (fullCoordinateCuts (k + 1))
    have restrict (color : EdgeColoring H (Fin q)) :
        ∃ f : WeakEmbedding U H, WeakCopyUsesAtMost color f 1 := by
      obtain ⟨f, palette, hsize, hpalette⟩ := hForces color
      let copy : WeakEmbedding U H :=
        ⟨f.val.comp includeU.val, f.property.comp includeU.property⟩
      refine ⟨copy, palette, hsize, ?_⟩
      intro e
      have edgeEq : weakCopyEdge copy e = weakCopyEdge f (weakCopyEdge includeU e) := by
        apply Subtype.ext
        exact (Sym2.map_map (g := f.val) (f := includeU.val) e.val).symm
      rw [edgeEq]
      exact hpalette (weakCopyEdge includeU e)
    have table := cutTableCondition_of_singleGuest hpos H hH restrict
    have lower := (fullCutTableCondition_iff_finiteUnionsNumber_le k q n hk hq).mp table
    omega

/-- Every actual two-colour host for the countable three-coordinate graph has dimension at least six. -/
theorem ordinalOmegaThree_twoColorHost_six_le (n : ℕ)
    {W : Type v} (H : SimpleGraph W) {β : Ordinal.{w}}
    (embedH : WeakEmbedding H (ordinalProductGraph (n + 1) β))
    (hForces : ∀ color : EdgeColoring H (Fin 2),
      ∃ f : WeakEmbedding (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{u})) H,
        WeakCopyUsesAtMost color f 1) :
    6 ≤ n + 1 := by
  have lower := ordinalMonochromaticHost_dimension_lower 2 2 n (by decide) (by decide)
    H embedH hForces
  simpa only [finiteUnionsNumber_two_two] using lower

end OrdinalGraphEmbeddings
