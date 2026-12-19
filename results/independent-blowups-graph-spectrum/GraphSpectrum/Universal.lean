module

public import GraphSpectrum.Minimal.Applications

@[expose] public section

/-!
# Universality and auxiliary capacity (§6.1)

For the lower bound evaluate at a minimizer on the product. For the
upper bound minimize at its second factor. The universal condition is
then read off from the minimal-point formula of §8.1.
-/

namespace GraphSpectrum

private theorem minimizer (G : Graph) : ∃ f ∈ spectrum, f G = G.capacity := by
  by_cases h : Nonempty G.V
  · exact (capacity_duality h).1
  · obtain ⟨f,hf⟩ := spectrum_nonempty
    have hs : IsSpectral f := hf
    have hc : G.card = 0 := Nat.eq_zero_of_le_zero
      (le_of_not_gt (fun hp => h (Fintype.card_pos_iff.mp hp)))
    refine ⟨f,hf,le_antisymm ?_ (hs.capacity_le G)⟩
    exact le_trans (by simpa [hc] using hs.le_card G) G.capacity_nonneg

private theorem bounded (G : Graph) :
    ∀ q ∈ ((fun g : Graph → ℝ => g G) '' minimals), q ≤ G.kappa := by
  rintro _ ⟨g,hg,rfl⟩
  exact spectral_le_packing hg.1 _

theorem capacity_product_bounds (G Z : Graph) :
    G.capacity * Z.capacity ≤ (G.strong Z).capacity ∧
    (G.strong Z).capacity ≤ G.kappa * Z.capacity := by
  obtain ⟨f,hf,he⟩ := minimizer (G.strong Z)
  obtain ⟨g,hg,hz⟩ := minimizer Z
  have fs : IsSpectral f := hf
  have gs : IsSpectral g := hg
  constructor
  · rw [← he, fs.mul]
    exact mul_le_mul (fs.capacity_le G) (fs.capacity_le Z) Z.capacity_nonneg (fs.nonneg G)
  · refine (gs.capacity_le _).trans ?_
    rw [gs.mul, hz]
    exact mul_le_mul_of_nonneg_right (spectral_le_packing hg G) Z.capacity_nonneg

theorem auxiliary_bounds (G : Graph) :
    G.capacity ≤ auxiliaryValue G ∧ auxiliaryValue G ≤ G.kappa := by
  rw [lambda_minimal_all]
  obtain ⟨f,hf⟩ := minimals_nonempty
  have fs : IsSpectral f := hf.1
  exact ⟨(fs.capacity_le G).trans
    (le_csSup ⟨_,bounded G⟩ ⟨f,hf,rfl⟩), csSup_le (minimals_nonempty.image _) (bounded G)⟩

theorem universal_iff_lambda (G : Graph) :
    (∀ Z : Graph, Nonempty Z.V → (G.strong Z).capacity = G.capacity * Z.capacity) ↔
      auxiliaryValue G = G.capacity := by
  rw [universal_iff G]
  constructor
  · intro h
    refine le_antisymm ?_ (auxiliary_bounds G).1
    rw [lambda_minimal_all]
    apply csSup_le (minimals_nonempty.image _)
    rintro _ ⟨f,hf,rfl⟩
    exact (h f hf).le
  · intro h g hg
    rw [lambda_minimal_all] at h
    have gs : IsSpectral g := hg.1
    exact le_antisymm ((le_csSup ⟨_,bounded G⟩ ⟨g,hg,rfl⟩).trans_eq h)
      (gs.capacity_le G)

theorem universal_of_capacity_eq {G : Graph} (h : G.capacity = G.kappa) (Z : Graph) :
    (G.strong Z).capacity = G.capacity * Z.capacity := by
  obtain ⟨hl,hu⟩ := capacity_product_bounds G Z
  rw [← h] at hu
  exact hu.antisymm hl

end GraphSpectrum
