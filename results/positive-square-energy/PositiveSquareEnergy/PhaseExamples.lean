module

public import PositiveSquareEnergy.CompleteSpectrum
public import PositiveSquareEnergy.CutConnectivity
public import PositiveSquareEnergy.CutInterior

@[expose] public section

/-!
# Phase examples

The ordinary complete graph on seven vertices leaves the principal branch at
t = 1. In a triangle with a pendant edge, eliminating the edge opposite the
cut vertex gives a nonreal increment at the same parameter.
-/

namespace PositiveSquareEnergy

open Finset Matrix SimpleGraph
open Complex (I)

/-- At t = 1 the continuous phase of an admissible realization of K₇ lies below −π. -/
theorem exists_realization_phase_ne_arg :
    ∃ R : Realization (⊤ : SimpleGraph (Fin 7)), phase R.matrix R.hermitian 1 < -Real.pi ∧
      phase R.matrix R.hermitian 1 ≠ (phaseMatrix R.matrix 1).det.arg := by
  let G := (⊤ : SimpleGraph (Fin 7))
  let R := Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)
  have hphase : phase R.matrix R.hermitian 1 < -Real.pi := by
    obtain ⟨j, hj, h⟩ := adjEigenvalues_complete (Fin 7)
    change phase ((⊤ : SimpleGraph (Fin 7)).adjMatrix ℂ)
      ((⊤ : SimpleGraph (Fin 7)).isHermitian_adjMatrix ℂ) 1 < -Real.pi
    rw [phase, ← sum_erase_add _ _ (mem_univ j), hj]
    rw [sum_congr rfl (g := fun _ => -(Real.pi / 4)) (by
      intro i hi
      rw [h i (mem_erase.mp hi).1, div_one, Real.arctan_neg, Real.arctan_one])]
    rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith [Real.arctan_lt_pi_div_two 6]
  exact ⟨R, hphase, (hphase.trans (Complex.neg_pi_lt_arg _)).ne⟩

private theorem rootIncrement_two_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℂ) (hC : C.IsHermitian) (b : V → ℂ) (hn : Fintype.card V = 2)
    (hc : ∀ i j, C i j = if i = j then 0 else 1) (hb : ∀ i, b i = 1) :
    rootIncrement C b 1 = 1 - I := by
  let v : V → ℂ := fun _ => (1 - I) / 2
  have hfix : C *ᵥ v = v := by
    funext i
    rw [Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ i)]
    rw [sum_congr rfl (g := fun _ => (1 - I) / 2) (by
      intro j hj
      simp only [hc, ite_eq_right (Ne.symm (mem_erase.mp hj).1), one_mul, v])]
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, hn, hc i i]
    simp [v]
  have hsolve : phaseMatrix C 1 *ᵥ v = b := by
    rw [phaseMatrix, Complex.ofReal_one, one_smul, add_mulVec, one_mulVec, smul_mulVec, hfix]
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb]
    dsimp [v]
    linear_combination -Complex.I_sq / 2
  have hinv : (phaseMatrix C 1)⁻¹ *ᵥ b = v := by
    have hd := isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero C hC one_pos)
    rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  rw [rootIncrement, hinv]
  simp [dotProduct, hb, v, hn]
  ring

/-- A bipartite side of a genuine cut can contribute a nonreal Schur increment. -/
theorem exists_bipartite_cut_nonreal_increment :
    let U : Finset (Fin 4) := {1, 2}
    ∃ (G : SimpleGraph (Fin 4)) (R : Realization G),
      G.Connected ∧ ¬(G.induce (↑(univ.erase (0 : Fin 4)) : Set (Fin 4))).Connected ∧
      CutSide G 0 U ∧ (G.induce (U : Set (Fin 4))).IsBipartite ∧
      let z := rootIncrement (R.cutInteriorMatrix U) (R.cutColumn 0 U) 1
      z = 1 - I ∧ z.im ≠ 0 := by
  intro U
  let G : SimpleGraph (Fin 4) := fromRel fun i j => i = 0 ∨ i = 1 ∧ j = 2
  let R := Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)
  have hG : G.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨0, ?_⟩
    intro i
    by_cases h : i = 0
    · subst i
      exact .refl _
    · exact (show G.Adj 0 i from ⟨Ne.symm h, Or.inl (Or.inl rfl)⟩).reachable
  have hcut : CutSide G 0 U := by
    dsimp only [G, U]
    exact ⟨by decide, by decide⟩
  have hn : Fintype.card (U : Set (Fin 4)) = 2 := (Fintype.card_coe U).trans (by decide)
  have hb : (G.induce (U : Set (Fin 4))).IsBipartite := by
    have h := (G.induce (U : Set (Fin 4))).colorable_of_fintype
    rwa [hn] at h
  have hz : rootIncrement (R.cutInteriorMatrix U) (R.cutColumn 0 U) 1 = 1 - I := by
    refine rootIncrement_two_vertices _ (R.cutInteriorMatrix_hermitian U) _ hn ?_ ?_
    · have hedge : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → G.Adj i j := by
        dsimp only [G, U]
        decide
      change ∀ i j : U, G.adjMatrix ℂ i.val j.val = if i = j then 0 else 1
      intro i j
      by_cases h : i = j
      · subst j
        simp
      · have ha := hedge i.val i.property j.val j.property (fun he => h (Subtype.ext he))
        rw [adjMatrix_apply, ite_eq_left ha, ite_eq_right h]
    · have hroot : ∀ i ∈ U, G.Adj i 0 := by
        dsimp only [G, U]
        decide
      change ∀ i : U, G.adjMatrix ℂ i.val 0 = 1
      intro i
      rw [adjMatrix_apply, ite_eq_left (hroot i.val i.property)]
  refine ⟨G, R, hG, hcut.not_connected_erase ?_ ?_, hcut, hb, hz, ?_⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · rw [hz]
    norm_num

end PositiveSquareEnergy
