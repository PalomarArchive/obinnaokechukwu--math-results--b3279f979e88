module

public import GraphSpectrum.Duality.Catalyst
public import GraphSpectrum.Capacity
public import GraphSpectrum.Reuse

@[expose] public section

/-!
# Spectral duality for Shannon capacity

Appendix A, equation (capacity). The catalyst is paid for only once. An
exponential gap would eventually exceed its fixed cardinality, so the
reciprocal capacity is a lower bound for every certified price.
-/

namespace GraphSpectrum

theorem catalyst_power_bound {U Z : Graph} {a b : ℕ} (hZ : Nonempty Z.V)
    (hc : ((Graph.edgeless 1).strong Z).copies b ≼ (U.strong Z).copies a) (n : ℕ) :
    (b : ℝ)^n ≤ Z.card * ((a : ℝ) * U.capacity)^n := by
  obtain ⟨h₁,h₂,h₃⟩ := reuse_all hZ hc n
  have h := Graph.alpha_mono (h₁.trans (h₂.trans h₃))
  rw [Graph.alpha_copies, Graph.alpha_copies] at h
  have hz : Nonempty (Graph.edgeless 1).V := ⟨⟨0, Nat.one_pos⟩⟩
  have low := Nat.le_mul_of_pos_right (b^n) (Graph.one_le_alpha (Graph.power_nonempty hz n))
  have hb : (b : ℝ)^n ≤ (Z.card : ℝ) * (a : ℝ)^n * (U.power n).alpha := by
    exact_mod_cast low.trans h
  rw [mul_pow, ← mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (U.alpha_power_le_capacity_pow n)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))

theorem catalyst_capacity_lower {U : Graph} (hU : Nonempty U.V) :
    1 / U.capacity ≤ sInf (catalystRatios (Graph.edgeless 1) U) := by
  apply le_csInf (catalystRatios_nonempty (U := Graph.edgeless 1) ⟨⟨0, Nat.one_pos⟩⟩ hU)
  rintro _ ⟨a,b,Z,ha,hb,hZ,hc,rfl⟩
  have hu := zero_lt_one.trans_le (Graph.one_le_capacity hU)
  apply (div_le_div_iff₀ hu (by exact_mod_cast hb : 0 < (b : ℝ))).2
  rw [one_mul]
  by_contra! h
  have hd := mul_pos (by exact_mod_cast ha : 0 < (a : ℝ)) hu
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Z.card : ℝ) ((one_lt_div hd).2 h)
  rw [div_pow, lt_div_iff₀ (pow_pos hd n)] at hn
  exact hn.not_ge (catalyst_power_bound hZ hc n)

/-- Equation (capacity), with an attaining spectral point. -/
theorem capacity_duality {U : Graph} (hU : Nonempty U.V) :
    IsLeast ((fun f : Graph → ℝ => f U) '' spectrum) U.capacity := by
  obtain ⟨f,hf,he⟩ := (catalyst_duality (U := Graph.edgeless 1) ⟨⟨0, Nat.one_pos⟩⟩ hU).1
  have fs : IsSpectral f := hf
  change f (Graph.edgeless 1) / f U = _ at he
  rw [fs.unit] at he
  have hu := zero_lt_one.trans_le (Graph.one_le_capacity hU)
  have he' := (one_div_le_one_div hu (fs.pos hU)).1 ((catalyst_capacity_lower hU).trans he.ge)
  refine ⟨⟨f,hf,le_antisymm he' (fs.capacity_le U)⟩, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (show IsSpectral g from hg).capacity_le U

end GraphSpectrum
