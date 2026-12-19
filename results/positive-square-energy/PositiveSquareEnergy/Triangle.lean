module

public import PositiveSquareEnergy.AttachmentDiagonal
public import PositiveSquareEnergy.SmallSet
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-!
# Triangle phases and the connected-set bound

For three roots the determinant has one term for the empty matching, three
single-edge terms and the two orientations of the triangle. Its positive real
part identifies the normalized phase. The sign of this phase controls the
net cost, including the case of a purely imaginary triangle product.
-/

namespace PositiveSquareEnergy

open Finset Matrix SimpleGraph MeasureTheory
open Complex (I)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three-vertex case of `eq:match`, on any ordered set of three labels. -/
theorem det_diagonal_add_I_smul_of_three (e : Fin 3 ≃ V) (A : Matrix V V ℂ)
    (hA : A.IsHermitian) (hd : ∀ i, A i i = 0) (a : V → ℝ) :
    (diagonal (fun v => (a v : ℂ)) + I • A).det =
      ((a (e 0) * a (e 1) * a (e 2) +
        a (e 0) * ‖A (e 1) (e 2)‖ ^ 2 + a (e 1) * ‖A (e 2) (e 0)‖ ^ 2 +
        a (e 2) * ‖A (e 0) (e 1)‖ ^ 2 : ℝ) : ℂ) -
      2 * I * ((A (e 0) (e 1) * A (e 1) (e 2) * A (e 2) (e 0)).re : ℂ) := by
  rw [← det_submatrix_equiv_self e, det_fin_three]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [hd]
  rw [← hA.apply (e 1) (e 0), ← hA.apply (e 2) (e 1), ← hA.apply (e 0) (e 2)]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem integral_pos_on_ray {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Ioi 0))
    (hp : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Set.Ioi (0 : ℝ), f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  have hsub : Set.Ioi 0 ⊆ Function.support f := fun t ht => (hp t ht).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi,
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

namespace Realization

variable {G : SimpleGraph V} (R : Realization G)

/-- A constant phase sign on the positive ray is also the sign of the loss in `eq:phase`. -/
theorem sign_baseWeight_sub_cost_of_phase (s : ℝ)
    (hs : ∀ t, 0 < t → Real.sign (phase R.matrix R.hermitian t) = s) :
    Real.sign (R.baseWeight - R.cost) = s := by
  rw [R.cost_eq_baseWeight_sub_integral, sub_sub_cancel]
  by_cases h : s = 0
  · subst s
    have hz : Set.EqOn (fun t => t * phase R.matrix R.hermitian t) (fun _ => 0) (Set.Ioi 0) :=
      fun t ht => mul_eq_zero_of_right _ (Real.sign_eq_zero_iff.mp (hs t ht))
    rw [setIntegral_congr_fun measurableSet_Ioi hz, integral_zero, mul_zero, Real.sign_zero]
  have hi : 0 < s * (∫ t in Set.Ioi (0 : ℝ), t * phase R.matrix R.hermitian t) := by
    rw [← integral_const_mul]
    refine integral_pos_on_ray (R.integrableOn_mul_phase.const_mul s) ?_
    intro t ht
    have hn : phase R.matrix R.hermitian t ≠ 0 := by
      rintro he
      exact h ((hs t ht).symm.trans (Real.sign_eq_zero_iff.mpr he))
    rw [mul_left_comm, ← hs t ht]
    exact mul_pos ht (Real.sign_mul_pos_of_ne_zero _ hn)
  have hv := Real.sign_apply_eq (phase R.matrix R.hermitian 1)
  rw [hs 1 one_pos] at hv
  have hπ : 0 < 2 / Real.pi := by positivity
  rcases hv with hneg | hz | hpos
  · rw [hneg, neg_one_mul, neg_pos] at hi
    exact (Real.sign_of_neg (mul_neg_of_pos_of_neg hπ hi)).trans hneg.symm
  · exact (h hz).elim
  · rw [hpos, one_mul] at hi
    exact (Real.sign_of_pos (mul_pos hπ hi)).trans hpos.symm

/-- Every term in the real matching sum is nonnegative, and the empty matching is positive. -/
theorem det_effectiveMatrix_re_pos_of_three (e : Fin 3 ≃ V) {t : ℝ} (ht : 0 < t) :
    0 < (R.effectiveMatrix t).det.re := by
  have ha (v : V) : 0 < R.effectiveDiagonal t v := ht.trans_le (R.le_effectiveDiagonal v ht)
  rw [effectiveMatrix, det_diagonal_add_I_smul_of_three e R.base (R.hermitian.submatrix _)
    (fun i => R.zero_diag (R.root i))]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (ha _) (ha _)) (ha _))
        (mul_nonneg (ha _).le (sq_nonneg _)))
      (mul_nonneg (ha _).le (sq_nonneg _)))
    (mul_nonneg (ha _).le (sq_nonneg _))

omit [Fintype V] [DecidableEq V] in
private theorem triangle_product_nonneg (e : Fin 3 ≃ V) :
    0 ≤ (R.base (e 0) (e 1) * R.base (e 1) (e 2) * R.base (e 2) (e 0)).re := by
  by_cases h₁ : R.base (e 0) (e 1) = 0
  · simp [h₁]
  by_cases h₂ : R.base (e 1) (e 2) = 0
  · simp [h₂]
  by_cases h₃ : R.base (e 2) (e 0) = 0
  · simp [h₃]
  exact R.triangleCondition _ _ _ ((R.support _ _).mpr ⟨e.injective.ne (by decide), h₁⟩)
    ((R.support _ _).mpr ⟨e.injective.ne (by decide), h₂⟩)
    ((R.support _ _).mpr ⟨e.injective.ne (by decide), h₃⟩)

/-- The phase sign in `lem:cycle` for a triangle, including zero real product. -/
theorem phase_sign_of_three (e : Fin 3 ≃ V) {t : ℝ} (ht : 0 < t) :
    Real.sign (phase R.matrix R.hermitian t) =
      -Real.sign (R.base (e 0) (e 1) * R.base (e 1) (e 2) * R.base (e 2) (e 0)).re := by
  have hr (x : ℝ) (hx : 0 < x) := R.det_effectiveMatrix_re_pos_of_three e hx
  have hp : phase R.matrix R.hermitian t = (R.effectiveMatrix t).det.arg :=
    R.phase_eq_arg_effectiveMatrix_of_re_pos hr ht
  have hi : (R.effectiveMatrix t).det.im =
      -(2 * (R.base (e 0) (e 1) * R.base (e 1) (e 2) * R.base (e 2) (e 0)).re) := by
    rw [effectiveMatrix, det_diagonal_add_I_smul_of_three e R.base (R.hermitian.submatrix _)
      (fun i => R.zero_diag (R.root i))]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]
  rw [hp]
  rcases (R.triangle_product_nonneg e).eq_or_lt with hz | hpos
  · have harg := Complex.arg_eq_zero_iff.mpr ⟨(hr t ht).le, by rw [hi, ← hz, mul_zero, neg_zero]⟩
    rw [harg, ← hz, Real.sign_zero, neg_zero]
  · have harg := Complex.arg_neg_iff.mpr (hi.trans_lt (neg_lt_zero.mpr (by positivity)))
    rw [Real.sign_of_neg harg, Real.sign_of_pos hpos]

/-- A positive real product gives strict excess over the base mass. A zero real product gives equality. -/
theorem sign_baseWeight_sub_cost_of_three (e : Fin 3 ≃ V) :
    Real.sign (R.baseWeight - R.cost) =
      -Real.sign (R.base (e 0) (e 1) * R.base (e 1) (e 2) * R.base (e 2) (e 0)).re := by
  exact R.sign_baseWeight_sub_cost_of_phase _ (fun _ ht => R.phase_sign_of_three e ht)

/-- On three vertices the triangle condition gives the full base mass lower bound. -/
theorem baseWeight_le_cost_of_three (hn : Fintype.card V = 3) :
    R.baseWeight ≤ R.cost := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  have hs := R.sign_baseWeight_sub_cost_of_three e
  by_contra! hl
  rw [Real.sign_of_pos (sub_pos.mpr hl)] at hs
  rcases (R.triangle_product_nonneg e).eq_or_lt with hz | hpos
  · rw [← hz, Real.sign_zero] at hs
    norm_num at hs
  · rw [Real.sign_of_pos hpos] at hs
    norm_num at hs

end Realization

/-- Each base edge contributes at least one unit to the three-vertex attachment lower bound. -/
theorem card_edgeFinset_le_attachmentInf_of_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V = 3) : (G.edgeFinset.card : ℝ) ≤ attachmentInf G := by
  have : Nonempty (Realization G) := realization_nonempty G
  exact le_ciInf fun R : Realization G =>
    R.card_edgeFinset_le_baseWeight.trans (R.baseWeight_le_cost_of_three hn)

omit [Fintype V] in
/-- The induced-triangle instance of `cor:unicyclic`, for any ambient vertex type. -/
theorem three_le_attachmentInf_of_isNClique (G : SimpleGraph V) (T : Finset V)
    (hT : G.IsNClique 3 T) : 3 ≤ attachmentInf (G.induce (T : Set V)) := by
  rw [induce_eq_top.mpr hT.isClique]
  have hn : Fintype.card (T : Set V) = 3 := (Fintype.card_coe T).trans hT.card_eq
  have h := card_edgeFinset_le_attachmentInf_of_three (⊤ : SimpleGraph (T : Set V)) hn
  rw [card_edgeFinset_top_eq_card_choose_two, hn] at h
  norm_num [Nat.choose] at h
  exact h

/-- Lemma `lem:smallset`. A connected strict-loss set is a tree on at most three vertices. -/
theorem smallSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (hu : U.Nonempty)
    (hc : (G.induce (U : Set V)).Connected)
    (hs : ∀ x ∈ U, attachmentInf G - attachmentInf (G.induce (↑(univ.erase x) : Set V)) < 1) :
    (G.induce (U : Set V)).IsTree ∧ U.card ≤ 3 := by
  exact smallSet_of_triangle_bound G U hu hc hs fun T _ hT =>
    three_le_attachmentInf_of_isNClique G T hT

end PositiveSquareEnergy
