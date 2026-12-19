module

public import GraphSpectrum.Minimal.Existence
public import GraphSpectrum.Minimal.Separation
public import GraphSpectrum.Parameters

@[expose] public section

/-!
# Testing capacity with an auxiliary graph (§8.1)

A strict failure at a minimal point yields one auxiliary graph witnessing
the same strict failure for capacities. The reverse direction only requires
a minimal minimizer at the denominator graph.
-/

namespace GraphSpectrum

private theorem product_ne {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    Nonempty (U.strong V).V := ⟨(Classical.choice hU, Classical.choice hV)⟩

/-- A strict ratio at a minimal point can be witnessed by capacities. -/
theorem auxiliary_witness {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V)
    {g : Graph → ℝ} (hg : g ∈ minimals) {p : ℝ} (hp : 0 < p) (h : p < g U / g V) :
    ∃ Z : Graph, Nonempty Z.V ∧ p < (U.strong Z).capacity / (V.strong Z).capacity := by
  let K := spectrum ∩ {f : Graph → ℝ | f U ≤ p * f V}
  have gs : IsSpectral g := hg.1
  have hc : IsCompact K := spectrum_compact.inter_right (isClosed_le (continuous_apply U)
    (continuous_const.mul (show Continuous (fun f : Graph → ℝ => f V) from continuous_apply V)))
  have hne : g ∉ K := fun hg' => ((lt_div_iff₀ (gs.pos hV)).1 h).not_ge hg'.2
  obtain ⟨Z,hZ,hsep⟩ :=
    minimal_separation hg hc Set.inter_subset_left hne (mul_pos hp (gs.pos hV))
  refine ⟨Z,hZ,(lt_div_iff₀ (Graph.capacity_pos (product_ne hV hZ))).2 ?_⟩
  obtain ⟨f,hf,he⟩ := (capacity_duality (product_ne hU hZ)).1
  have fs : IsSpectral f := hf
  change f (U.strong Z) = _ at he
  rw [← he, fs.mul]
  by_cases hk : f U ≤ p * f V
  · calc
      _ ≤ p * g (V.strong Z) := mul_le_mul_of_nonneg_left (gs.capacity_le _) hp.le
      _ = p * g V * g Z := by rw [gs.mul, mul_assoc]
      _ < f Z := hsep f ⟨hf,hk⟩
      _ ≤ _ := le_mul_of_one_le_left (fs.nonneg _) (fs.one_le hU)
  · calc
      _ ≤ p * f (V.strong Z) := mul_le_mul_of_nonneg_left (fs.capacity_le _) hp.le
      _ = p * f V * f Z := by rw [fs.mul, mul_assoc]
      _ < _ := mul_lt_mul_of_pos_right (lt_of_not_ge hk) (fs.pos hZ)

theorem minimal_ratios_bounded {U V : Graph} (hV : Nonempty V.V) :
    BddAbove (minimalRatios U V) := by
  refine ⟨(U.card : ℝ), ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have gs : IsSpectral g := hg.1
  exact (div_le_self (gs.nonneg U) (gs.one_le hV)).trans (gs.le_card U)

theorem minimal_ratios_nonempty (U V : Graph) : (minimalRatios U V).Nonempty :=
  minimals_nonempty.image _

theorem capacity_ratios_nonempty (U V : Graph) : (capacityRatios U V).Nonempty :=
  ⟨_, Graph.edgeless 1, ⟨⟨0, Nat.one_pos⟩⟩, rfl⟩

private theorem auxiliary_upper {U V : Graph} (hV : Nonempty V.V) :
    ∀ q ∈ capacityRatios U V, q ≤ sSup (minimalRatios U V) := by
  rintro _ ⟨Z,hZ,rfl⟩
  obtain ⟨g,hg,he⟩ := (capacity_minimal (product_ne hV hZ)).1
  have gs : IsSpectral g := hg.1
  change g (V.strong Z) = _ at he
  have h₁ : g U / g V ≤ sSup (minimalRatios U V) :=
    le_csSup (minimal_ratios_bounded hV) ⟨g,hg,rfl⟩
  refine le_trans ?_ h₁
  rw [← he]
  refine le_trans (div_le_div_of_nonneg_right (gs.capacity_le _) (gs.nonneg _)) ?_
  rw [gs.mul, gs.mul, mul_div_mul_right _ _ (gs.pos hZ).ne']

theorem capacity_ratios_bounded {U V : Graph} (hV : Nonempty V.V) :
    BddAbove (capacityRatios U V) := ⟨_, auxiliary_upper hV⟩

/-- Equation (aux), with no attainment assumed over the minimal points. -/
theorem auxiliary_ratio {U V : Graph} (hU : Nonempty U.V) (hV : Nonempty V.V) :
    sSup (capacityRatios U V) = sSup (minimalRatios U V) := by
  apply le_antisymm (csSup_le (capacity_ratios_nonempty U V) (auxiliary_upper hV))
  apply csSup_le (minimal_ratios_nonempty U V)
  rintro _ ⟨g,hg,rfl⟩
  have hb : BddAbove (capacityRatios U V) := capacity_ratios_bounded hV
  have pos : 0 < sSup (capacityRatios U V) := by
    have h₁ : Nonempty (Graph.edgeless 1).V := ⟨⟨0, Nat.one_pos⟩⟩
    exact (div_pos (Graph.capacity_pos (product_ne hU h₁))
      (Graph.capacity_pos (product_ne hV h₁))).trans_le (le_csSup hb ⟨_,h₁,rfl⟩)
  by_contra! h
  obtain ⟨Z,hZ,hgap⟩ := auxiliary_witness hU hV hg pos h
  exact hgap.not_ge (le_csSup hb ⟨Z,hZ,rfl⟩)

/-- The unit denominator specializes the ratio formula to Λ. -/
theorem lambda_minimal {U : Graph} (hU : Nonempty U.V) :
    auxiliaryValue U = sSup ((fun g : Graph → ℝ => g U) '' minimals) := by
  let I := Graph.edgeless 1
  have hI : Nonempty I.V := ⟨⟨0,Nat.one_pos⟩⟩
  have cap (Z : Graph) : (I.strong Z).capacity = Z.capacity :=
    ((I.strong_comm Z).trans Z.strong_one).capacity_eq
  have aux : auxiliaryValue U = sSup (capacityRatios U I) := by
    simp only [auxiliaryValue, capacityRatios, cap]
  rw [aux, auxiliary_ratio hU hI]
  congr 1
  apply Set.image_congr
  intro g hg
  have gs : IsSpectral g := hg.1
  simp [I,gs.unit]

end GraphSpectrum
