module
public import OrdinalGraphEmbeddings.Hierarchy
import all OrdinalGraphEmbeddings.Hierarchy
import all OrdinalGraphEmbeddings.Product

/-! # The dimension theorem at all positive dimensions

The one-coordinate source is included: necessity is then exactly the
standing positivity of the target dimension. Sufficiency is the same
actual ordinal padding weak embedding, not an induced-copy claim. -/
public section
open scoped Ordinal
universe u v

namespace OrdinalGraphEmbeddings

theorem ordinalProductHom_dimension_le_positive {r s : ℕ}
    {α : Ordinal.{u}} {β : Ordinal.{v}} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hα : Ordinal.omega0 ≤ α) (f : ordinalProductGraph r α →g ordinalProductGraph s β) :
    r ≤ s := by
  by_cases hh : 2 ≤ r
  · exact ordinalProductHom_dimension_le hh hα f
  · omega

/-- The actual injective padding witness at the same source ordinal. -/
def ordinalProductWeakEmbedding_of_le {r s : ℕ} {α : Ordinal.{u}}
    (hrs : r ≤ s) (hα : Ordinal.omega0 ≤ α) :
    WeakEmbedding (ordinalProductGraph r α) (ordinalProductGraph s α) :=
  ⟨ordinalPaddingHom hrs (Ordinal.omega0_pos.trans_le hα),
    ordinalPaddingHom_injective hrs (Ordinal.omega0_pos.trans_le hα)⟩

/-- Theorem 1 for every pair of positive dimensions, including r=1. -/
theorem ordinalProductHom_exists_iff_positive (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (α : Ordinal.{u}) (hα : Ordinal.omega0 ≤ α) :
    (∃ β : Ordinal.{u}, Nonempty (ordinalProductGraph r α →g ordinalProductGraph s β)) ↔
      r ≤ s := by
  constructor
  · rintro ⟨_,⟨f⟩⟩
    exact ordinalProductHom_dimension_le_positive hr hs hα f
  · intro hrs
    exact ⟨α,⟨(ordinalProductWeakEmbedding_of_le hrs hα).val⟩⟩

end OrdinalGraphEmbeddings
