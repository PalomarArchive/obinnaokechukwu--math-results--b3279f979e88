module

public import GraphSpectrum.Fritz.Separation
public import GraphSpectrum.Witnesses

@[expose] public section

/-!
# Non-density of Fritz's fractional construction

The pentagon witness from §6.2 separates a spectral point from the closed
blow-up law in §6.3.
-/

namespace GraphSpectrum

universe u

/-- Corollary 1.3. Fritz's fractional points are neither dense nor exhaustive. -/
theorem fritz_not_dense :
    ¬ spectrum ⊆ closure Fritz.points.{u} ∧ Fritz.points.{u} ≠ spectrum := by
  obtain ⟨f, hf, hstrict⟩ := pentagon_witnesses (2^24) (Or.inl rfl)
  have hC : Nonempty (Graph.cycle 5).V := ⟨(0 : Fin 5)⟩
  have hm : 0 < (2 : ℕ)^24 := pow_pos (by decide) _
  exact fritz_of_strict hC hm hf hstrict

end GraphSpectrum
