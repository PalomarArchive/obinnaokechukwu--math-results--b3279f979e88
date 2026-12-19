module

public import GraphSpectrum.Comparison

@[expose] public section

/-!
# Compactness of the spectrum (§2)

Every law is a closed condition on coordinates. Use the interval product
directly, without choosing a countable list of graph representatives.
-/

namespace GraphSpectrum

theorem spectrum_closed : IsClosed spectrum := by
  have eq : spectrum = {f : Graph → ℝ |
      (∀ X, 0 ≤ f X) ∧ f (Graph.edgeless 1) = 1 ∧
      (∀ X Y, f (X.add Y) = f X + f Y) ∧
      (∀ X Y, X ≼ Y → f X ≤ f Y) ∧
      ∀ X Y, f (X.strong Y) = f X * f Y} := by
    ext f
    change IsSpectral f ↔ _
    exact ⟨fun h => ⟨h.nonneg,h.unit,h.add,fun _ _ => h.mono,h.mul⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,fun {_ _} => h.2.2.2.1 _ _⟩,h.2.2.2.2⟩⟩
  have c (X : Graph) : Continuous (fun f : Graph → ℝ => f X) := continuous_apply X
  rw [eq]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun X => isClosed_le continuous_const (c X)) ?_
  refine IsClosed.inter (isClosed_eq (c _) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun X => isClosed_iInter fun Y => ?_) ?_
  · exact isClosed_eq (c _) ((c X).add (c Y))
  refine IsClosed.inter (isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_iInter fun _ => isClosed_le (c X) (c Y)) ?_
  exact isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_eq (c _) ((c X).mul (c Y))

theorem spectrum_compact : IsCompact spectrum := by
  have hb : IsCompact (Set.Icc (0 : Graph → ℝ) (fun X => (X.card : ℝ))) := isCompact_Icc
  apply hb.of_isClosed_subset spectrum_closed
  intro f hf
  have hs : IsSpectral f := hf
  exact ⟨hs.nonneg, hs.le_card⟩

end GraphSpectrum
