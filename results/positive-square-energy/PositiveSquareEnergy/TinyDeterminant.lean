module

public import PositiveSquareEnergy.Triangle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-! # The imaginary sign of a determinant on at most four vertices

Expand by principal subsets. Even subsets give real terms, singletons
vanish, and the two orientations on a triple contribute a nonpositive
imaginary part under the triangle condition.
-/

namespace PositiveSquareEnergy

open Matrix Finset
open Complex (I)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each principal minor receives the diagonal entries on its complement. -/
theorem det_diagonal_add_eq_sum_principal (A : Matrix V V ℂ) (a : V → ℂ) :
    (diagonal a + A).det = ∑ s : Finset V, (∏ i ∈ sᶜ, a i) *
      (A.submatrix (Subtype.val : s → V) Subtype.val).det := by
  let D := (detRowAlternating : (V → ℂ) [⋀^V]→ₗ[ℂ] ℂ)
  rw [add_comm]
  change D (A.row + (diagonal a).row) = _
  rw [D.map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  have rows : s.piecewise A.row (diagonal a).row =
      fun i => (if i ∈ sᶜ then a i else 1) • s.piecewise A.row (1 : Matrix V V ℂ).row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi]
    · simp [Finset.piecewise, hi, Matrix.one_apply, Matrix.diagonal_apply]
  rw [rows, D.map_smul_univ, Fintype.prod_ite_mem, smul_eq_mul]
  exact congrArg ((∏ i ∈ sᶜ, a i) * ·) (det_piecewise_one_eq_submatrix_det A s)

theorem det_I_smul_im_eq_zero_of_even (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (he : Even (Fintype.card V)) : (I • A).det.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (I • A).det = (I • A).det
  rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, hA.eq, neg_smul, Matrix.det_neg, he.neg_one_pow, one_mul]

private theorem det_I_smul_im_nonpos (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (hd : ∀ i, A i i = 0) (hp : ∀ i j k, 0 ≤ (A i j * A j k * A k i).re)
    (hn : Fintype.card V ≤ 4) : (I • A).det.im ≤ 0 := by
  rcases Nat.even_or_odd (Fintype.card V) with he | ho
  · exact (det_I_smul_im_eq_zero_of_even A hA he).le
  have hodd : Fintype.card V = 1 ∨ Fintype.card V = 3 := by
    obtain ⟨k, hk⟩ := ho
    omega
  rcases hodd with hone | hthree
  · obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hone
    have : Subsingleton V := ⟨fun i j => (hx i).trans (hx j).symm⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ x]
    simp [hd]
  · let e := (Fintype.equivFinOfCardEq hthree).symm
    have hdet := det_diagonal_add_I_smul_of_three e A hA hd (fun _ => 0)
    simp only [Complex.ofReal_zero, Matrix.diagonal_zero, zero_add, zero_mul, add_zero,
      zero_sub] at hdet
    have hi : ((2 : ℂ) * I).im = 2 := by norm_num
    rw [hdet, Complex.neg_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, hi]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (hp _ _ _))

/-- Only three-element subsets can contribute an imaginary part in the tiny case of lem:glue. -/
theorem det_diagonal_add_I_smul_im_nonpos_of_card_le_four {G : SimpleGraph V}
    (A : Matrix V V ℂ) (hA : A.IsHermitian) (hd : ∀ i, A i i = 0)
    (hs : HasSupport A G) (htri : TriangleCondition A G)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : Fintype.card V ≤ 4) :
    (diagonal (fun i => (a i : ℂ)) + I • A).det.im ≤ 0 := by
  have hp (i j k : V) : 0 ≤ (A i j * A j k * A k i).re := by
    have adj (x y : V) (hne : A x y ≠ 0) : G.Adj x y :=
      (hs _ _).mpr ⟨by rintro rfl; exact hne (hd _), hne⟩
    by_cases hij : A i j = 0
    · simp [hij]
    by_cases hjk : A j k = 0
    · simp [hjk]
    by_cases hki : A k i = 0
    · simp [hki]
    exact htri i j k (adj _ _ hij) (adj _ _ hjk) (adj _ _ hki)
  rw [det_diagonal_add_eq_sum_principal, Complex.im_sum]
  refine Finset.sum_nonpos fun s _ => ?_
  rw [← Complex.ofReal_prod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  refine mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun i _ => ha i) ?_
  let B : Matrix s s ℂ := A.submatrix Subtype.val Subtype.val
  change (I • B).det.im ≤ 0
  exact det_I_smul_im_nonpos B (hA.submatrix _) (fun i => hd i.val)
    (fun i j k => hp i.val j.val k.val) ((Fintype.card_coe s).trans_le ((card_le_univ s).trans hn))

end PositiveSquareEnergy
