module

public import PositiveSquareEnergy.VertexDeterminant
public import PositiveSquareEnergy.OneSidedPhase

@[expose] public section

/-!
# Strict phase comparison at a shared vertex

Positive forest factors leave the argument of the scalar Schur
complement on each side and on their union. The two imaginary parts
are bounded separately, with no sign assumption on either one.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Real

theorem arctan_two_mul_lt_two_mul_arctan {x : ℝ} (hx : 0 < x) :
    arctan (2 * x) < 2 * arctan x := by
  rw [two_mul (arctan x), ← sub_lt_iff_lt_add, sub_eq_add_neg, ← Real.arctan_neg,
    arctan_add (show 2 * x * -x < 1 by nlinarith), arctan_lt_arctan_iff]
  rw [div_lt_iff₀ (by nlinarith : 0 < 1 - 2 * x * -x)]
  nlinarith [show 0 < x ^ 3 by positivity]

private theorem graphPhase_of_positive_factor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (q : ℝ → ℂ)
    (hq : ∀ x, 0 < x → 0 < (q x).re)
    (hd : ∀ x, 0 < x → ∃ r : ℝ, 0 < r ∧ graphPhaseDet H x = (r : ℂ) * q x)
    {t : ℝ} (ht : 0 < t) :
    graphPhase H t = arctan ((q t).im / (q t).re) := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < (graphPhaseDet H x).re := by
    obtain ⟨r, hr, he⟩ := hd x hx
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hr (hq x hx)
  have hphase : graphPhase H t = (graphPhaseDet H t).arg :=
    phase_eq_arg_of_re_pos _ (H.isHermitian_adjMatrix ℂ) hp ht
  obtain ⟨r, hr, he⟩ := hd t ht
  rw [hphase, he, Complex.arg_real_mul _ hr, arg_eq_arctan_of_re_pos _ (hq t ht)]

private theorem tan_pentagonPhase_pos {t : ℝ} (ht : 0 < t) : 0 < tan (pentagonPhase t) := by
  rw [pentagonPhase, Real.tan_arctan]
  positivity

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} {U : Finset V}

theorem graphPhase_insert_eq_arctan (hu : u ∉ U)
    (ha : (G.induce (U : Set V)).IsAcyclic) {t : ℝ} (ht : 0 < t) :
    graphPhase (G.induce (↑(insert u U) : Set V)) t =
      arctan ((graphRootIncrement G u U t).im / (t + (graphRootIncrement G u U t).re)) := by
  let q (x : ℝ) := (x : ℂ) + graphRootIncrement G u U x
  have hq (x : ℝ) (hx : 0 < x) : 0 < (q x).re := by
    rw [show (q x).re = x + (graphRootIncrement G u U x).re by simp [q]]
    exact add_pos_of_pos_of_nonneg hx (graphRootIncrement_re_nonneg G u U hx)
  have hd (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧
      graphPhaseDet (G.induce (↑(insert u U) : Set V)) x = (r : ℂ) * q x := by
    obtain ⟨r, hr, he⟩ := graphPhaseDet_pos_of_isAcyclic _ ha hx
    exact ⟨r, hr, by rw [graphPhaseDet_insert G hu hx, he]⟩
  simpa [q] using graphPhase_of_positive_factor _ q hq hd ht

theorem graphRootIncrement_im_le_of_phase (hu : u ∉ U)
    (ha : (G.induce (U : Set V)).IsAcyclic) {t : ℝ} (ht : 0 < t)
    (hp : graphPhase (G.induce (↑(insert u U) : Set V)) t ≤ pentagonPhase t) :
    (graphRootIncrement G u U t).im ≤
      (t + (graphRootIncrement G u U t).re) * tan (pentagonPhase t) := by
  rw [graphPhase_insert_eq_arctan G hu ha ht] at hp
  have hx := add_pos_of_pos_of_nonneg ht (graphRootIncrement_re_nonneg G u U ht)
  rw [mul_comm, ← div_le_iff₀ hx, ← arctan_le_arctan_iff, pentagonPhase, Real.tan_arctan]
  exact hp

variable {G} [Fintype V]

theorem CutSide.graphPhase_eq_arctan_sum (h : CutSide G u U)
    (ha : (G.induce (U : Set V)).IsAcyclic)
    (hb : (G.induce (↑((univ \ U).erase u) : Set V)).IsAcyclic)
    {t : ℝ} (ht : 0 < t) :
    let z₁ := graphRootIncrement G u U t
    let z₂ := graphRootIncrement G u ((univ \ U).erase u) t
    graphPhase G t = arctan ((z₁.im + z₂.im) / (t + z₁.re + z₂.re)) := by
  intro z₁ z₂
  let W := (univ \ U).erase u
  let q (x : ℝ) := (x : ℂ) + graphRootIncrement G u U x + graphRootIncrement G u W x
  have hq (x : ℝ) (hx : 0 < x) : 0 < (q x).re := by
    simp only [q, Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hx
      (graphRootIncrement_re_nonneg G u U hx)) (graphRootIncrement_re_nonneg G u W hx)
  have hd (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ graphPhaseDet G x = (r : ℂ) * q x := by
    obtain ⟨r, hr, he⟩ := graphPhaseDet_pos_of_isAcyclic _ ha hx
    obtain ⟨s, hs, hf⟩ := graphPhaseDet_pos_of_isAcyclic _ hb hx
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    rw [h.graphPhaseDet_sum hx, he, hf, Complex.ofReal_mul]
  simpa [q, W, z₁, z₂] using graphPhase_of_positive_factor G q hq hd ht

theorem CycleVertexSplit.graphPhase_le_arctan_two_mul_tan (h : CycleVertexSplit G u U)
    {t : ℝ} (ht : 0 < t) :
    graphPhase G t ≤ arctan (2 * tan (pentagonPhase t)) := by
  let W := (univ \ U).erase u
  have h₁ := graphRootIncrement_im_le_of_phase G h.cut.notMem h.acyclic_left ht
    (graphPhase_one_sided h.connected_left
      (h.card_left.trans (Fintype.card_coe _).symm) ht).2.1
  have hp : graphPhase (G.induce (↑(insert u W) : Set V)) t ≤ pentagonPhase t := by
    rw [show insert u W = univ \ U from insert_erase h.cut.mem_exterior]
    exact (graphPhase_one_sided h.connected_right
      (h.card_right.trans (Fintype.card_coe _).symm) ht).2.1
  have h₂ := graphRootIncrement_im_le_of_phase G (show u ∉ W from notMem_erase _ _)
    h.acyclic_right ht hp
  have hx := graphRootIncrement_re_nonneg G u U ht
  have hy := graphRootIncrement_re_nonneg G u W ht
  have hd := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ht hx) hy
  rw [h.cut.graphPhase_eq_arctan_sum h.acyclic_left h.acyclic_right ht,
    arctan_le_arctan_iff, div_le_iff₀ hd]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul, mul_comm (2 * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (tan_pentagonPhase_pos ht).le

theorem CycleVertexSplit.graphPhase_lt_two_mul_pentagon (h : CycleVertexSplit G u U)
    {t : ℝ} (ht : 0 < t) :
    graphPhase G t < 2 * pentagonPhase t := by
  refine (h.graphPhase_le_arctan_two_mul_tan ht).trans_lt ?_
  have hs := arctan_two_mul_lt_two_mul_arctan (tan_pentagonPhase_pos ht)
  simpa only [pentagonPhase, Real.tan_arctan] using hs

end PositiveSquareEnergy
