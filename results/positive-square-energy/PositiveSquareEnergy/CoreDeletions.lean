module

public import PositiveSquareEnergy.CoreExamples
public import PositiveSquareEnergy.CutConnectivity
public import PositiveSquareEnergy.DeletionLoss

@[expose] public section

/-!
# Vertex deletion in the two rank-two cores

The two larger dots of the bridged pentagons are cut vertices. In the
three-path graph every single-vertex deletion preserves connectedness.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

/-- The bridge endpoints in the central graph of `fig:cores` are cut vertices. -/
theorem jStar_bridge_endpoints_cut :
    jStar.Connected ∧ ∀ v : Fin 5 ⊕ Fin 5, v = .inl 0 ∨ v = .inr 0 →
      ¬(jStar.induce (↑(univ.erase v) : Set (Fin 5 ⊕ Fin 5))).Connected := by
  refine ⟨jStar_connected, fun v hv => ?_⟩
  let U : Finset (Fin 5 ⊕ Fin 5) := (univ.image Sum.inl).erase v
  have hs : CutSide jStar v U := by
    refine ⟨notMem_erase _ _, ?_⟩
    intro x hx y hxy
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    rcases y with j | j
    · by_cases hy : (Sum.inl j : Fin 5 ⊕ Fin 5) = v
      · exact .inr hy
      · exact .inl (mem_erase.mpr ⟨hy, mem_image_of_mem Sum.inl (mem_univ j)⟩)
    · obtain ⟨rfl, rfl⟩ := (jStar_adj_cross i j).mp hxy
      exact .inr (hv.resolve_left hne.symm).symm
  have hi : U.Nonempty := by
    refine ⟨.inl 1, ?_⟩
    rcases hv with rfl | rfl <;> simp [U]
  have ho : (univ \ insert v U).Nonempty := by
    refine ⟨.inr 1, ?_⟩
    rcases hv with rfl | rfl <;> simp [U]
  exact hs.not_connected_erase hi ho

/-- Deleting any one vertex in the rightmost graph of `fig:cores` leaves it connected. -/
theorem thetaCore_deletionsConnected : DeletionsConnected thetaCore := by
  rintro (a | ⟨k, i⟩)
  · obtain ⟨b, hb⟩ := exists_ne a
    let S : Set ThetaVertex := ↑(univ.erase (.inl a : ThetaVertex))
    let root : S := ⟨.inl b, by simp [S, hb]⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
    rintro ⟨j | ⟨k, j⟩, hj⟩
    · have hja : j ≠ a := fun he => (mem_erase.mp hj).1 (congrArg Sum.inl he)
      have he : j = b := by omega
      subst j
      exact .refl _
    · let near : S := ⟨.inr (k, b), by simp [S]⟩
      have hnear : (thetaCore.induce S).Adj root near := rfl
      by_cases hbj : b = j
      · subst j
        exact hnear.reachable
      · refine hnear.reachable.trans (Adj.reachable ?_)
        exact ⟨rfl, hbj⟩
  · obtain ⟨l, hl⟩ := exists_ne k
    let S : Set ThetaVertex := ↑(univ.erase (.inr (k, i) : ThetaVertex))
    let H := thetaCore.induce S
    let tip (j : Fin 2) : S := ⟨.inl j, by simp [S]⟩
    let mid (j : Fin 2) : S := ⟨.inr (l, j), by simp [S, hl]⟩
    have hrow : H.Reachable (tip 0) (tip 1) := by
      have h₀ : H.Adj (tip 0) (mid 0) := rfl
      have hmid : H.Adj (mid 0) (mid 1) := ⟨rfl, by decide⟩
      have h₁ : H.Adj (mid 1) (tip 1) := rfl
      exact (h₀.reachable.trans hmid.reachable).trans h₁.reachable
    have ht (j : Fin 2) : H.Reachable (tip 0) (tip j) := by
      fin_cases j
      · exact .refl _
      · exact hrow
    refine (connected_iff_exists_forall_reachable _).mpr ⟨tip 0, ?_⟩
    rintro ⟨j | ⟨m, j⟩, hj⟩
    · exact ht j
    · exact (ht j).trans (Adj.reachable rfl)

end PositiveSquareEnergy
