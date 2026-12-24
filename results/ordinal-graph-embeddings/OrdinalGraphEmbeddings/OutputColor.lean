module
public import OrdinalGraphEmbeddings.AlternatingWalk
public import Mathlib.Data.Finset.Max
import all OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.AlternatingWalk
import all OrdinalGraphEmbeddings.Interface

public section
open scoped Ordinal
universe u v w

namespace OrdinalGraphEmbeddings

private theorem noInfiniteStrictDescent {X : Type*} [LT X] [WellFoundedLT X]
    (f : ℕ → X) : ¬ ∀ n, f (n+1) < f n := by
  intro hd
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact hmin (f (n+1)) ⟨n+1, rfl⟩ (hd n)

/-- The type-colouring has no infinite monochromatic directed walk. -/
theorem typeColor_noInfiniteMonochromaticWalk (r : ℕ) :
    NoInfiniteMonochromaticWalk (fun a : DirectedArc r ↦ a.drop) := by
  intro arcs meet ⟨i, hc⟩
  apply noInfiniteStrictDescent (fun n ↦ (arcs n).source i)
  intro n
  rw [← meet n]
  change ∀ n, (arcs n).drop = i at hc
  rw [← hc n]
  exact (arcs n).isDrop.2.1

/-- Coordinates that strictly decrease under an arbitrary edge-preserving map. -/
noncomputable def outputDrops {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hα : Ordinal.omega0 ≤ α) (f : ordinalProductGraph r α →g ordinalProductGraph s β)
    (a : DirectedArc r) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun j ↦
    f (natTupleToOrdinal hα a.target) j < f (natTupleToOrdinal hα a.source) j)

/-- Actual edge preservation supplies an output drop for every source arc. -/
theorem outputDrops_nonempty {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) (a : DirectedArc r) :
    (outputDrops hα f a).Nonempty := by
  classical
  obtain ⟨_, j, _, h⟩ := f.map_adj (directedDrop_ordinal_adj hr hα a.drop a.isDrop)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- The colour in the manuscript: the least output coordinate that decreases. -/
noncomputable def leastOutputDrop {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) (a : DirectedArc r) : Fin s :=
  (outputDrops hα f a).min' (outputDrops_nonempty hr hα f a)

/-- The selected ordinal coordinate decreases and is the least such one. -/
theorem leastOutputDrop_spec {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) (a : DirectedArc r) :
    f (natTupleToOrdinal hα a.target) (leastOutputDrop hr hα f a) <
      f (natTupleToOrdinal hα a.source) (leastOutputDrop hr hα f a) ∧
    ∀ j : Fin s, f (natTupleToOrdinal hα a.target) j <
      f (natTupleToOrdinal hα a.source) j → leastOutputDrop hr hα f a ≤ j := by
  classical
  have hm : leastOutputDrop hr hα f a ∈ outputDrops hα f a :=
    Finset.min'_mem _ (outputDrops_nonempty hr hα f a)
  refine ⟨(Finset.mem_filter.mp hm).2, ?_⟩
  intro j hj
  have hjm : j ∈ outputDrops hα f a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  exact Finset.min'_le (outputDrops hα f a) j hjm

/-- The output-derived colouring rules out an infinite ordinal descent. -/
theorem leastOutputDrop_noInfiniteMonochromaticWalk {r s : ℕ}
    {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) :
    NoInfiniteMonochromaticWalk (leastOutputDrop hr hα f) := by
  intro arcs meet ⟨j, hc⟩
  apply noInfiniteStrictDescent (fun n ↦ f (natTupleToOrdinal hα (arcs n).source) j)
  intro n
  rw [← meet n, ← hc n]
  exact (leastOutputDrop_spec hr hα f (arcs n)).1

end OrdinalGraphEmbeddings
