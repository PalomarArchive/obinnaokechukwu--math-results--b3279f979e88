module

public import GraphSpectrum.Perfect.Equality
public import GraphSpectrum.Perfect.Replicate
public import GraphSpectrum.Counts

@[expose] public section

/-! # Perfect outer graphs (§6)

Every spectral point agrees with capacity on a perfect graph, so the
two sides of the sandwich agree for any choice of the inner graph.
-/

namespace GraphSpectrum

theorem perfect_graph (G : Graph) (h : G.Perfect) :
    ∀ f ∈ spectrum, ∀ H : Graph, f (G.lex H) = f G * f H := by
  intro f hf H
  change IsSpectral f at hf
  have hfg : f G = G.capacity :=
    le_antisymm ((spectral_le_packing hf G).trans_eq (perfect_capacity G h).symm)
      (hf.capacity_le G)
  obtain ⟨hl, hu⟩ := spectral_sandwich hf G H
  exact le_antisymm hu (by rw [hfg]; exact hl)

end GraphSpectrum
