module

public import WienerOrientations.Excess

@[expose] public section

/-! Attainment of the minimum Wiener index over all orientations (§1). -/
namespace WienerOrientations
noncomputable section

variable {V : Type*} [Fintype V]

def minimum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Digraph V, Orients G D ∧ wiener D = n}

theorem orientation_exists (G : SimpleGraph V) : ∃ D, Orients G D := by
  let label := Fintype.equivFin V
  refine ⟨⟨fun x y => G.Adj x y ∧ label x < label y⟩, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      rcases lt_or_gt_of_ne (label.injective.ne h.ne) with lt | gt
      · exact Or.inl ⟨h, lt⟩
      · exact Or.inr ⟨h.symm, gt⟩
    · rintro (h|h)
      · exact h.1
      · exact h.1.symm
  · intro x y hxy hyx
    exact lt_asymm hxy.2 hyx.2

theorem minimum_attained (G : SimpleGraph V) : ∃ D, Orients G D ∧ wiener D = minimum G := by
  obtain ⟨D, h⟩ := orientation_exists G
  apply Nat.sInf_mem (s := {n | ∃ A, Orients G A ∧ wiener A = n})
  exact ⟨wiener D, D, h, rfl⟩

end
end WienerOrientations
