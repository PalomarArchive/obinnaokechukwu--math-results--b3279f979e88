module

public import PositiveSquareEnergy.Cost
public import PositiveSquareEnergy.GluingBounds
public import PositiveSquareEnergy.Copies
public import PositiveSquareEnergy.SeparatedPhase
public import PositiveSquareEnergy.TinyDeterminant

@[expose] public section

/-! # The tiny gluing inequality

When the separated base has order at most four, the imaginary part of
its Schur increment is nonpositive. The fixed copied realization on the
retained side then gives the full separated base weight in the cost bound.
-/

namespace PositiveSquareEnergy

open Finset MeasureTheory Real
open Set (Ioi)

universe w

namespace Realization

variable {V : Type w} [DecidableEq V] {G : SimpleGraph V} (R : Realization G)
    {u : V} {U : Finset V}

/-- Eliminate the same separated realization in two ways and compare imaginary parts. -/
theorem cutIncrement_im_nonpos_of_card_le_four (h : CutSide G u U)
    (hb : (G.induce (U : Set V)).IsBipartite) (hcard : (insert u U).card ≤ 4)
    {t : ℝ} (ht : 0 < t) :
    (rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t).im ≤ 0 := by
  let B := R.cutSeparated h
  have hn : Fintype.card (↑(insert u U) : Set V) ≤ 4 :=
    (Fintype.card_coe _).trans_le hcard
  have hsign : (B.effectiveMatrix t).det.im ≤ 0 := by
    exact det_diagonal_add_I_smul_im_nonpos_of_card_le_four B.base
      (B.hermitian.submatrix B.root) (fun i => B.zero_diag (B.root i))
      B.support B.triangleCondition (B.effectiveDiagonal t)
      (fun i => ht.le.trans (B.le_effectiveDiagonal i ht)) hn
  obtain ⟨a, ha, he⟩ := (R.cutSeparated h).det_phaseMatrix_eq_effectiveMatrix ht
  obtain ⟨b, hb', hc⟩ := R.det_phaseMatrix_cutInterior_pos U hb ht
  rw [R.det_phaseMatrix_cutSeparated h ht, hc] at he
  have hi := congrArg Complex.im he
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    zero_add, zero_mul, add_zero] at hi
  exact nonpos_of_mul_nonpos_right
    (hi.trans_le (mul_nonpos_of_nonneg_of_nonpos ha.le hsign)) hb'

/-- A nonpositive imaginary increment charges the entire separated base weight. -/
theorem attachmentInf_add_baseWeight_le_cost_of_cutIncrement_im_nonpos [Fintype V]
    (h : CutSide G u U) (hb : (G.induce (U : Set V)).IsBipartite)
    (hy : ∀ t, 0 < t → (rootIncrement (R.cutInteriorMatrix U) (R.cutColumn u U) t).im ≤ 0) :
    attachmentInf (G.induce (↑(univ \ U) : Set V)) + (R.cutSeparated h).baseWeight ≤ R.cost := by
  obtain ⟨T, _, hphase, hd⟩ := R.copies h hb
  have hi : (∫ t in Ioi (0 : ℝ),
      t * (phase R.matrix R.hermitian t - phase T.matrix T.hermitian t)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := hphase t ht
    rw [max_eq_right (hy t ht), zero_div] at hp
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hp
  have hmul := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 / π) hi
  linarith only [hd, hmul, T.attachmentInf_le]

end Realization

/-- The small-side clause of the gluing lemma, including a singleton retained graph. -/
theorem tinyGluing : TinyGluing.{w} := by
  intro V fv dv G dg u U h hb hcard
  have : Nonempty (Realization G) := realization_nonempty G
  refine le_ciInf fun R : Realization G => ?_
  have hy := fun t ht => R.cutIncrement_im_nonpos_of_card_le_four h hb hcard (t := t) ht
  exact (add_le_add_right (R.cutSeparated h).card_edgeFinset_le_baseWeight _).trans
    (R.attachmentInf_add_baseWeight_le_cost_of_cutIncrement_im_nonpos h hb hy)

end PositiveSquareEnergy
