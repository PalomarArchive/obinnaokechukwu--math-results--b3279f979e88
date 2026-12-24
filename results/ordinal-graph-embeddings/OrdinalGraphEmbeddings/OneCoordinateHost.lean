module
public import OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.Product

/-! # The one-coordinate host obstruction -/

public section
open scoped Ordinal
universe u v w

namespace OrdinalGraphEmbeddings

/-- A one-coordinate ordinal product has no edge. -/
theorem ordinalProduct_one_not_adj {β : Ordinal.{v}} (x y : ProductVertex 1 β) :
    ¬ (ordinalProductGraph 1 β).Adj x y := by
  rintro ⟨i,j,hxy,hyx⟩
  have hEq : i = j := Subsingleton.elim _ _
  exact (lt_asymm hxy) (hEq.symm ▸ hyx)

/-- Every finite product of dimension at least two over an infinite ordinal has an edge. -/
theorem ordinalProduct_hasEdge {r : ℕ} {α : Ordinal.{u}} (hr : 2 ≤ r)
    (hα : Ordinal.omega0 ≤ α) :
    ∃ x y : ProductVertex r α, (ordinalProductGraph r α).Adj x y := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro he
    have hval := congrArg Fin.val he
    change (1 : ℕ) = 0 at hval
    omega
  let u : Set.Iio α := ⟨0, Ordinal.omega0_pos.trans_le hα⟩
  let v : Set.Iio α := ⟨1, Ordinal.one_lt_omega0.trans_le hα⟩
  have huv : u < v := by
    change (0 : Ordinal) < 1
    exact zero_lt_one
  let x : ProductVertex r α := fun k => if k = i then u else v
  let y : ProductVertex r α := fun k => if k = i then v else u
  refine ⟨x, y, i, j, ?_, ?_⟩
  · simpa [x,y] using huv
  · simpa [x,y,hji] using huv

/-- An edge-containing ordinal product cannot map to any weakly one-coordinate-representable host. -/
theorem ordinalProduct_noHom_toOneCoordinateHost {r : ℕ} {α : Ordinal.{u}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α) {V : Type w} (H : SimpleGraph V)
    {β : Ordinal.{v}} (embedH : WeakEmbedding H (ordinalProductGraph 1 β)) :
    ¬ Nonempty (ordinalProductGraph r α →g H) := by
  rintro ⟨f⟩
  obtain ⟨x,y,hxy⟩ := ordinalProduct_hasEdge hr hα
  exact ordinalProduct_one_not_adj _ _ (embedH.val.map_adj (f.map_adj hxy))

end OrdinalGraphEmbeddings
