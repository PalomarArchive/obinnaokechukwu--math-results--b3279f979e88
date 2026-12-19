module

public import AdderBounds.Capacity

@[expose] public section
/-! # Independently encoded finite label sets give Cartesian codebooks -/
namespace AdderBounds
variable {n t : ℕ} {L : Fin t → Type} [∀ j, Fintype (L j)]
variable (e : ∀ j, L j → Word n (Fin 2))
def encoded (z : ∀ j, L j) : Word n ℕ := fun i => ∑ j, (e j (z j) i).val
def images : Books t n := fun j => Finset.univ.image (e j)

private def present (z : ∀ j, L j) : Message (images e) :=
  fun j => ⟨e j (z j), Finset.mem_image.mpr ⟨z j, Finset.mem_univ _, rfl⟩⟩

private lemma onto : Function.Surjective (present e) := by
  intro x
  have h (j : Fin t) : ∃ a, e j a = (x j).val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (x j).property
    exact ⟨a, ha⟩
  choose z hz using h
  exact ⟨z, funext fun j => Subtype.ext (hz j)⟩

theorem encoded_product (hne : Nonempty (∀ j, L j)) (hinj : Function.Injective (encoded e)) :
    ZeroError (images e) ∧
    Fintype.card (Message (images e)) = ∏ j, Fintype.card (L j) := by
  have equation (z : ∀ j, L j) : output (images e) (present e z) = encoded e z := rfl
  have hi : Function.Injective (present e) := by
    intro x y h
    apply hinj
    rw [← equation, ← equation, h]
  constructor
  · obtain ⟨z⟩ := hne
    refine ⟨fun j => ⟨_, (present e z j).property⟩, ?_⟩
    intro x y h
    obtain ⟨a, rfl⟩ := onto e x
    obtain ⟨b, rfl⟩ := onto e y
    exact congrArg (present e) (hinj h)
  · rw [← Fintype.card_congr (Equiv.ofBijective _ ⟨hi, onto e⟩), Fintype.card_pi]

theorem encoded_lower (hn : 0 < n) (hcount : 0 < ∏ j, Fintype.card (L j))
    (hinj : Function.Injective (encoded e)) :
    Real.logb 2 (∏ j, Fintype.card (L j) : ℕ) / n ≤ capacity t := by
  have hne : Nonempty (∀ j, L j) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_pi]
    exact hcount)
  obtain ⟨he, hcard⟩ := encoded_product e hne hinj
  simpa only [rate_eq_log_card he, hcard] using lower_transfer hn _ he
end AdderBounds
