module

public import Mathlib.Algebra.BigOperators.Field
public import GraphSpectrum.Codes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Real Fourier coordinates of cycles

In §6.1, the real and imaginary parts of each Fourier mode carry the
same weight. Character orthogonality gives the Gram entries before
division by `r * c`. The real constant mode is the handle coordinate.
-/
noncomputable section
open ZMod
namespace GraphSpectrum.Cycles

variable {r : ℕ} [NeZero r]

/-- Scaled eigenvalue at a frequency, shared by its two real coordinates. -/
def weight (c : ℝ) (i : ZMod r × Bool) : ℝ := c + (stdAddChar i.1).re

private def coord (x : ZMod r) (i : ZMod r × Bool) : ℝ :=
  if i.2 then (stdAddChar (i.1 * x)).re else (stdAddChar (i.1 * x)).im

private lemma char_neg (x : ZMod r) :
    stdAddChar (-x) = (starRingEnd ℂ) (stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (toCircle x)

private lemma re_sub (x y : ZMod r) :
    (stdAddChar (x - y)).re =
      (stdAddChar x).re * (stdAddChar y).re + (stdAddChar x).im * (stdAddChar y).im := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, char_neg, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add]

private lemma mode_sum (x y : ZMod r) :
    ∑ k, (stdAddChar (k * (x - y))).re = if x = y then (r : ℝ) else 0 := by
  rw [← Complex.re_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar r), ZMod.card]
  by_cases h : x = y <;> simp [sub_eq_zero, h]

private lemma paired_product (c : ℝ) (k x y : ZMod r) :
    ∑ b : Bool, weight c (k, b) * coord x (k, b) * coord y (k, b) =
      c * (stdAddChar (k * (x - y))).re +
        ((stdAddChar (k * (x - y - 1))).re + (stdAddChar (k * (y - x - 1))).re) / 2 := by
  rw [Fintype.sum_bool]
  simp only [weight, coord, Bool.false_eq_true, ↓reduceIte]
  rw [mul_sub k (x - y) 1, mul_sub k (y - x) 1, mul_one, ← neg_sub x y, mul_neg,
    re_sub, re_sub, char_neg, Complex.conj_re, Complex.conj_im, mul_sub k x y, re_sub]
  ring

private lemma gram (c : ℝ) (x y : ZMod r) :
    ∑ i, weight c i * coord x i * coord y i =
      c * (if x = y then (r : ℝ) else 0) +
        ((if x - y = 1 then (r : ℝ) else 0) + (if y - x = 1 then (r : ℝ) else 0)) / 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [paired_product]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
    mode_sum, mode_sum, mode_sum]

private lemma adj_of_sub_eq_one (hr : 5 ≤ r) (x y : Fin r)
    (h : finEquiv r x - finEquiv r y = 1) : (SimpleGraph.cycleGraph r).Adj x y := by
  have he : x - y = 1 := (finEquiv r).injective (by rw [map_sub, map_one, h])
  apply SimpleGraph.cycleGraph_adj'.mpr
  exact .inl (by rw [he, Fin.val_one', Nat.mod_eq_of_lt (by omega)])

/-- The Fourier family has constant coordinate one, weighted square sum `r * c`,
and zero products on distinguishable pairs. -/
theorem fourier_vectors (hr : 5 ≤ r) (c : ℝ) :
    ∃ u : (Graph.cycle r).V → ZMod r × Bool → ℝ,
      (∀ x, u x (0, true) = 1) ∧
      (∀ x, ∑ i, weight c i * u x i * u x i = (r : ℝ) * c) ∧
      (∀ x y, ¬ (Graph.cycle r).conf x y → ∑ i, weight c i * u x i * u y i = 0) := by
  refine ⟨fun x => coord (finEquiv r x), ?_, ?_, ?_⟩
  · intro x
    simp [coord, AddChar.map_zero_eq_one]
  · intro x
    have : Fact (1 < r) := ⟨by omega⟩
    rw [gram]
    simp [mul_comm]
  · intro x y hxy
    have ne : finEquiv r x ≠ finEquiv r y :=
      fun h => hxy (.inl ((finEquiv r).injective h))
    have h₁ : finEquiv r x - finEquiv r y ≠ 1 :=
      fun h => hxy (.inr (adj_of_sub_eq_one hr x y h))
    have h₂ : finEquiv r y - finEquiv r x ≠ 1 :=
      fun h => hxy (.inr (adj_of_sub_eq_one hr y x h).symm)
    rw [gram]
    simp [ne, h₁, h₂]

end GraphSpectrum.Cycles
