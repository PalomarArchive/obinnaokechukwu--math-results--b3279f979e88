module

public import GraphSpectrum.Duality

@[expose] public section

/-!
# Minimal spectral points (§8)

A chain has a simultaneous lower bound by compactness. This avoids indexing
graph representatives while implementing the nested minimization in §8.
-/

namespace GraphSpectrum

/-- Each point has a minimal minorant, chosen independently of any test graph. -/
theorem minimal_below {f : Graph → ℝ} (hf : f ∈ spectrum) :
    ∃ g ∈ minimals, g ≤ f := by
  have lower : ∀ c ⊆ spectrum, IsChain (fun x y => y ≤ x) c →
      ∀ y ∈ c, ∃ b ∈ spectrum, ∀ z ∈ c, b ≤ z := by
    intro c hc hchain y hy
    let _ : Nonempty c := ⟨⟨y, hy⟩⟩
    let K := fun z : c => spectrum ∩ Set.Iic z.val
    have compact : ∀ z, IsCompact (K z) := fun _ => spectrum_compact.inter_right isClosed_Iic
    have down : Directed (· ⊇ ·) K := by
      intro a b
      obtain ⟨w,hw,hwa,hwb⟩ := hchain.directedOn a a.property b b.property
      exact ⟨⟨w,hw⟩, fun _ hz => ⟨hz.1,hz.2.trans hwa⟩, fun _ hz => ⟨hz.1,hz.2.trans hwb⟩⟩
    have ne : ∀ z, (K z).Nonempty := fun z => ⟨z, hc z.property, le_refl z.val⟩
    obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K down ne compact (fun z => (compact z).isClosed)
    exact ⟨b, (Set.mem_iInter.1 hb ⟨y,hy⟩).1, fun z hz => (Set.mem_iInter.1 hb ⟨z,hz⟩).2⟩
  obtain ⟨g,hgf,hg⟩ := zorn_ge_nonempty₀ spectrum lower f hf
  exact ⟨g, ⟨hg.1,fun _ hh h => le_antisymm h (hg.2 hh h)⟩, hgf⟩

theorem minimals_nonempty : minimals.Nonempty := by
  obtain ⟨_,hf⟩ := spectrum_nonempty
  obtain ⟨g,hg,_⟩ := minimal_below hf
  exact ⟨g,hg⟩

/-- The capacity minimum can be taken over minimal spectral points. -/
theorem capacity_minimal {U : Graph} (hU : Nonempty U.V) :
    IsLeast ((fun f : Graph → ℝ => f U) '' minimals) U.capacity := by
  obtain ⟨f,hf,he⟩ := (capacity_duality hU).1
  obtain ⟨g,hg,hgf⟩ := minimal_below hf
  have gs : IsSpectral g := hg.1
  refine ⟨⟨g,hg,le_antisymm ((hgf U).trans he.le) (gs.capacity_le U)⟩, ?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact (show IsSpectral k from hk.1).capacity_le U

end GraphSpectrum
