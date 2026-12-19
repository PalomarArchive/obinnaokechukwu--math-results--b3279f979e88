module

public import GraphSpectrum.Fritz.Labels

@[expose] public section

/-!
# Scaling the fractional invariant

In §6.3 the graph in Fritz's convention is the complement of `X`. Repeating
a labelling makes its denominator divisible by `m` without changing its ratio.
Regrouping the labels then gives the two bounds on the infimum.
-/

namespace GraphSpectrum.Fritz

universe u

private theorem eta_le_ratio (F : Family.{u}) (X : Graph) {j e : ℕ}
    (hj : 0 < j) (he : 0 < e) (h : Labels F X j e) :
    eta F X ≤ (j : ℝ) / e := by
  unfold eta
  refine csInf_le ?_ ⟨j, e, hj, he, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨a, b, _, _, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem le_eta (F : Family.{u}) (X : Graph) (hX : Nonempty X.V) {a : ℝ}
    (h : ∀ j e : ℕ, 0 < j → 0 < e → Labels F X j e → a ≤ (j : ℝ) / e) :
    a ≤ eta F X := by
  unfold eta
  apply le_csInf
  · obtain ⟨j, hj, hL⟩ := labels_one F X hX
    exact ⟨_, j, 1, hj, Nat.one_pos, hL, rfl⟩
  · rintro _ ⟨j, e, hj, he, hL, rfl⟩
    exact h j e hj he hL

/-- The fractional invariant of any semiring family scales under independent blow-ups. -/
theorem blowup_eta (F : Family.{u}) (X : Graph) (hX : Nonempty X.V)
    {m : ℕ} (hm : 0 < m) : eta F (X.blowup m) = m * eta F X := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply le_antisymm
  · rw [← div_le_iff₀' hm']
    apply le_eta F X hX
    intro j e hj he h
    have hB : Labels F (X.blowup m) (m * j) e :=
      (labels_blowup_iff F X m _ _).mpr (labels_repeat F X m h)
    rw [div_le_iff₀' hm']
    have hbound := eta_le_ratio F (X.blowup m) (Nat.mul_pos hm hj) he hB
    simpa only [Nat.cast_mul, mul_div_assoc] using hbound
  · have hB : Nonempty (X.blowup m).V := hX.map fun x => (x, ⟨0, hm⟩)
    apply le_eta F (X.blowup m) hB
    intro j e hj he h
    have hX' := (labels_blowup_iff F X m j e).mp h
    rw [← le_div_iff₀' hm']
    have hbound := eta_le_ratio F X hj (Nat.mul_pos hm he) hX'
    simpa only [Nat.cast_mul, div_mul_eq_div_div_swap] using hbound

end GraphSpectrum.Fritz
