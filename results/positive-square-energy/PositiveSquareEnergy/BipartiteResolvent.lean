module

public import PositiveSquareEnergy.Resolvent

@[expose] public section

/-!
# Bipartite interiors in the Schur formula

The inverse of t²I + C² preserves the two colour classes, and multiplying it
by C exchanges them. For an interior attached through one root, the root column
is supported on the colour opposite that root, making the increment real.
-/

namespace PositiveSquareEnergy

open Matrix
open scoped ComplexOrder

section Color

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem denom_entry (C : Matrix V V ℂ) (c : V → Fin 2)
    (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) (t : ℝ) (i j : V) (hij : c i ≠ c j) :
    resolventDenom C t i j = 0 := by
  have hne : i ≠ j := fun e => hij (congrArg c e)
  rw [resolventDenom, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero,
    zero_add, pow_two, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : C i k = 0
  · rw [h, zero_mul]
  by_cases h' : C k j = 0
  · rw [h', mul_zero]
  have h₁ := hc i k h
  have h₂ := hc k j h'
  omega

/-- The inverse denominator preserves each of the two colour classes. -/
theorem resolventInv_apply_eq_zero_of_color_ne (C : Matrix V V ℂ) (hC : C.IsHermitian)
    (c : V → Fin 2) (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) {t : ℝ} (ht : 0 < t)
    (i j : V) (hij : c i ≠ c j) : (resolventDenom C t)⁻¹ i j = 0 := by
  let d (k : V) : ℂ := if c k = c i then 1 else 0
  have hp : Commute (diagonal d) (resolventDenom C t) := by
    show diagonal d * resolventDenom C t = resolventDenom C t * diagonal d
    ext x y
    rw [diagonal_mul, mul_diagonal]
    by_cases he : c x = c y
    · simp only [d, he, mul_comm]
    · rw [denom_entry C c hc t x y he, mul_zero, zero_mul]
  let := (resolventDenom_posDef C hC ht).isUnit.invertible
  have he := hp.invOf_right.eq
  rw [Matrix.invOf_eq_nonsing_inv] at he
  have e := congrArg (fun B : Matrix V V ℂ => B i j) he
  simpa [diagonal_mul, mul_diagonal, d, Ne.symm hij] using e

/-- Multiplication by C takes the inverse denominator to the opposite colour blocks. -/
theorem resolventMul_apply_eq_zero_of_color_eq (C : Matrix V V ℂ) (hC : C.IsHermitian)
    (c : V → Fin 2) (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j) {t : ℝ} (ht : 0 < t)
    (i j : V) (hij : c i = c j) : (C * (resolventDenom C t)⁻¹) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : C i k = 0
  · rw [h, zero_mul]
  have hk := hc i k h
  rw [hij] at hk
  rw [resolventInv_apply_eq_zero_of_color_ne C hC c hc ht k j (Ne.symm hk), mul_zero]

/-- The Schur increment is real when the root column is supported on one colour class. -/
theorem rootIncrement_im_eq_zero_of_bipartite (C : Matrix V V ℂ) (hC : C.IsHermitian)
    (b : V → ℂ) (c : V → Fin 2) (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j)
    (a : Fin 2) (hb : ∀ i, b i ≠ 0 → c i = a) {t : ℝ} (ht : 0 < t) :
    (rootIncrement C b t).im = 0 := by
  have hz : star b ⬝ᵥ ((C * (resolventDenom C t)⁻¹) *ᵥ b) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : b i = 0
    · simp [hi]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    by_cases hj : b j = 0
    · rw [hj, mul_zero]
    change (C * (resolventDenom C t)⁻¹) i j * b j = 0
    rw [resolventMul_apply_eq_zero_of_color_eq C hC c hc ht i j ((hb i hi).trans (hb j hj).symm),
      zero_mul]
  have hr := (Complex.nonneg_iff.mp (resolvent_form_nonneg C hC b ht)).2
  rw [rootIncrement_eq C hC b ht, hz, mul_zero, sub_zero, Complex.mul_im, Complex.ofReal_im,
    ← hr, mul_zero, zero_mul, add_zero]

end Color

namespace Realization

variable {V : Type*} {G : SimpleGraph V} (R : Realization G)

/-- All indices of one attachment except its root, including any disconnected components. -/
abbrev Interior (v : V) := {i : R.Index // R.group i = v ∧ i ≠ R.root v}

/-- The principal matrix C on one attachment interior. -/
def interiorMatrix (v : V) : Matrix (R.Interior v) (R.Interior v) ℂ :=
  R.matrix.submatrix Subtype.val Subtype.val

/-- The root column b restricted to that interior. -/
def interiorColumn (v : V) (i : R.Interior v) : ℂ := R.matrix i.val (R.root v)

/-- Each principal interior matrix is Hermitian. -/
theorem interiorMatrix_hermitian (v : V) : (R.interiorMatrix v).IsHermitian :=
  R.hermitian.submatrix _

/-- Every interior has a two-colouring with the root column supported on a single colour. -/
theorem interior_coloring (v : V) :
    ∃ c : R.Interior v → Fin 2, (∀ i j, R.interiorMatrix v i j ≠ 0 → c i ≠ c j) ∧
      ∃ a : Fin 2, ∀ i, R.interiorColumn v i ≠ 0 → c i = a := by
  obtain ⟨c⟩ := R.bipartite
  refine ⟨fun i => c i.val, ?_, if c (R.root v) = 0 then 1 else 0, ?_⟩
  · intro i j hn
    change R.matrix i.val j.val ≠ 0 at hn
    have he : i.val ≠ j.val := fun e => hn (e ▸ R.zero_diag _)
    exact c.valid ⟨he, Or.inl ⟨i.property.1.trans j.property.1.symm, hn⟩⟩
  · intro i hn
    have he : c i.val ≠ c (R.root v) :=
      c.valid ⟨i.property.2, Or.inl ⟨i.property.1.trans (R.group_root v).symm, hn⟩⟩
    change c i.val = (if c (R.root v) = 0 then 1 else 0)
    exact (show ∀ x y : Fin 2, x ≠ y → x = (if y = 0 then 1 else 0) by decide) _ _ he

variable [DecidableEq V]

/-- The diagonal increment of any attachment is real, for every positive parameter. -/
theorem rootIncrement_interior_im (v : V) {t : ℝ} (ht : 0 < t) :
    (rootIncrement (R.interiorMatrix v) (R.interiorColumn v) t).im = 0 := by
  obtain ⟨c, hc, a, hb⟩ := R.interior_coloring v
  exact rootIncrement_im_eq_zero_of_bipartite _ (R.interiorMatrix_hermitian v) _ c hc a hb ht

/-- Eliminating an attachment interior removes a strictly positive real determinant factor. -/
theorem det_phaseMatrix_interior_pos (v : V) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (phaseMatrix (R.interiorMatrix v) t).det = (r : ℂ) := by
  obtain ⟨c, hc, _⟩ := R.interior_coloring v
  exact det_phaseMatrix_pos_of_bipartite _ (R.interiorMatrix_hermitian v) c hc ht

end Realization
end PositiveSquareEnergy
