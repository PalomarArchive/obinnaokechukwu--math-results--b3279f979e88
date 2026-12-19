module

public import GraphSpectrum.Fritz.Blowup

@[expose] public section

/-!
# Pointwise separation of Fritz's fractional points (§6.3)

The blow-up law equates two continuous functions of a spectral point, so it
holds throughout the closure of the fractional points.
-/

namespace GraphSpectrum

universe u

/-- A strict blow-up inequality at one spectral point rules out density and equality. -/
theorem fritz_of_strict {X : Graph} (hX : Nonempty X.V) {m : ℕ} (hm : 0 < m)
    {f : Graph → ℝ} (hf : f ∈ spectrum) (hstrict : f (X.blowup m) < m * f X) :
    ¬ spectrum ⊆ closure Fritz.points.{u} ∧ Fritz.points.{u} ≠ spectrum := by
  have hB : Nonempty (X.blowup m).V := hX.map fun x => (x, (⟨0, hm⟩ : Fin m))
  have heq : Set.EqOn (fun g : Graph → ℝ => g (X.blowup m))
      (fun g => m * g X) Fritz.points.{u} := by
    rintro g ⟨_, F, _, hF⟩
    simpa only [hF, dite_eq_left hB, dite_eq_left hX] using Fritz.blowup_eta F X hX hm
  have hnd : ¬ spectrum ⊆ closure Fritz.points.{u} := by
    intro hdense
    apply hstrict.ne
    exact heq.closure (continuous_apply _) (continuous_const.mul (continuous_apply _)) (hdense hf)
  exact ⟨hnd, fun h => hnd (h.symm.subset.trans subset_closure)⟩

end GraphSpectrum
