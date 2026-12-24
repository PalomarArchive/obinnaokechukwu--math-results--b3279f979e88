module
public import OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.Interface

/-! # Ordinal product graphs and separated tuples

This module defines the actual graph of equation (1) and its
edge-preserving (not necessarily induced) embeddings. -/

public section
open scoped Ordinal
universe u v

namespace OrdinalGraphEmbeddings

/-- An injective edge-preserving map; nonedges need not be preserved. -/
abbrev WeakEmbedding {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :=
  {f : G →g H // Function.Injective f}

/-- Literal zero padding, with original coordinates in their original positions. -/
def ordinalPad {r s : ℕ} {α : Ordinal.{u}} (hα : 0 < α) (x : ProductVertex r α) :
    ProductVertex s α :=
  fun i ↦ if hi : i.val < r then x ⟨i.val, hi⟩ else ⟨0, hα⟩

/-- The zero-padding map is an adjacency homomorphism. -/
def ordinalPaddingHom {r s : ℕ} {α : Ordinal.{u}} (hrs : r ≤ s) (hα : 0 < α) :
    ordinalProductGraph r α →g ordinalProductGraph s α where
  toFun := ordinalPad hα
  map_rel' := by
    rintro x y ⟨i, j, hi, hj⟩
    refine ⟨Fin.castLE hrs i, Fin.castLE hrs j, ?_, ?_⟩
    · simpa [ordinalPad, i.isLt] using hi
    · simpa [ordinalPad, j.isLt] using hj

/-- Padding is injective, giving the manuscript's edge-preserving embedding. -/
theorem ordinalPaddingHom_injective {r s : ℕ} {α : Ordinal.{u}} (hrs : r ≤ s) (hα : 0 < α) :
    Function.Injective (ordinalPaddingHom hrs hα) := by
  intro x y h
  funext i
  have h' := congrFun h (Fin.castLE hrs i)
  change ordinalPad hα x (Fin.castLE hrs i) =
    ordinalPad hα y (Fin.castLE hrs i) at h'
  simpa [ordinalPad, i.isLt] using h'

end OrdinalGraphEmbeddings
