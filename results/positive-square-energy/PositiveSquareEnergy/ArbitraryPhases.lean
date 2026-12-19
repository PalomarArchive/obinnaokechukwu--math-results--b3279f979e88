module

public import PositiveSquareEnergy.PhaseCone
public import PositiveSquareEnergy.PhaseDeletion
public import PositiveSquareEnergy.PhaseCut
public import PositiveSquareEnergy.CutCounts

@[expose] public section

/-!
# Both energy signs for arbitrary phases

The auxiliary graph infimum is at least n−1 by connected induction.
Projection handles a cut vertex and the global deletion bound handles
the case where every vertex deletion is connected. The cone comparison
then applies to both signs of the original matrix.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

universe u

theorem phase_edge_penalty (s : ℝ) : 1 ≤ 2 * s ^ 2 + 2 * max (1 - s) 0 ^ 2 := by
  rcases le_total s 1 with hs | hs
  · rw [max_eq_left (sub_nonneg.mpr hs)]
    nlinarith [sq_nonneg (2 * s - 1)]
  rw [max_eq_right (sub_nonpos.mpr hs)]
  nlinarith

theorem phase_deletion_strict {n D x : ℝ} (hn : 3 ≤ n) (hD : 0 < D) (hx : 0 ≤ x)
    (hlt : x < n - 1) :
    (n - 1) * (D * x / (D + x)) < (n - 1) * (D * (n - 1) / (D + (n - 1))) := by
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < n - 1)
  rw [div_lt_div_iff₀ (by linarith : 0 < D + x) (by linarith : 0 < D + (n - 1))]
  linarith only [mul_pos (sq_pos_of_pos hD) (sub_pos.mpr hlt)]

theorem phase_deletion_endpoint {n D : ℝ} (hn : 3 ≤ n) (hD : 0 < D)
    (hb : D ≤ n * (n - 1) * (n - 2)) :
    (n - 1) * (D * (n - 1) / (D + (n - 1))) ≤ n * (n - 2) := by
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < D + (n - 1))]
  linarith only [hb]

variable {V : Type u} [Fintype V]

/-- Retain both ordered defects and the two diagonal entries at any edge. -/
theorem PhaseWitness.one_le_cost_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (Z : PhaseWitness G) {i j : V} (h : G.Adj i j) : 1 ≤ Z.cost := by
  classical
  have hform := (Z.posSemidef.submatrix ![i,j]).dotProduct_mulVec_nonneg ![1, -1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Z.symmetric j i] at hform
  have hpair (f : V → ℝ) (hn : ∀ k, 0 ≤ f k) : f i + f j ≤ ∑ k, f k := by
    rw [← sum_pair h.ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hn k
  have hdiag : 2 * Z.matrix i j ≤ Z.matrix.trace := by
    have ht := hpair (fun k => Z.matrix k k) (fun k => Z.entry_nonneg k k)
    change 2 * Z.matrix i j ≤ ∑ k, Z.matrix k k
    linarith only [hform, ht]
  have he (u v : V) : Z.defect u v ^ 2 ≤ ∑ k, Z.defect u k ^ 2 :=
    single_le_sum (fun _ _ => sq_nonneg _) (mem_univ v)
  have hb := (add_le_add (he i j) (he j i)).trans
    (hpair (fun u => ∑ k, Z.defect u k ^ 2) (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  rw [Z.defect_comm j i, ← two_mul] at hb
  refine le_trans ?_ (add_le_add hdiag hb)
  have hp := phase_edge_penalty (Real.sqrt (Z.matrix i j))
  rw [Real.sq_sqrt (Z.entry_nonneg _ _)] at hp
  simpa only [PhaseWitness.defect, ite_eq_left h] using hp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem phase_deletion_parameter_le (hn : 3 ≤ Fintype.card V) :
    2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
  have hcard : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ (Fintype.card V : ℝ) - 2)
  have hb : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hle (i : V) : G.degree i ≤ Fintype.card V - 1 :=
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts i)
    simpa using sum_le_sum (s := univ) (fun i _ => hle i)
  have hr := Nat.cast_le (α := ℝ) |>.mpr hb
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
    Nat.cast_one] using hr

variable [DecidableEq V]

/-- The global estimate contradicts a value below n−1 when all deletions satisfy induction. -/
theorem card_sub_one_le_phaseInf_of_deletions (hn : 3 ≤ Fintype.card V)
    (hm : 0 < G.edgeFinset.card)
    (hd : ∀ v : V, (Fintype.card V : ℝ) - 2 ≤ phaseInf (G.induce (↑(univ.erase v) : Set V))) :
    (Fintype.card V : ℝ) - 1 ≤ phaseInf G := by
  let D := 2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 2)
  have hn' : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hm)) (by linarith)
  have hl := sum_le_sum (s := univ) (fun v _ => hd v)
  rw [sum_const, card_univ, nsmul_eq_mul] at hl
  by_contra! hlt
  have hu := (phase_deletion_strict hn' hD (phaseInf_nonneg G) hlt).trans_le
    (phase_deletion_endpoint hn' hD (phase_deletion_parameter_le G hn))
  exact (not_lt_of_ge (hl.trans (phaseInf_sum_deletions G hn hm))) hu

/-- The auxiliary relaxation has value at least the connected graph order minus one. -/
theorem card_sub_one_le_phaseInf (hc : G.Connected) :
    (Fintype.card V : ℝ) - 1 ≤ phaseInf G := by
  induction hV : Fintype.card V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    rw [← hV]
    by_cases hn : Fintype.card V ≤ 1
    · have he : (Fintype.card V : ℝ) ≤ 1 := by exact_mod_cast hn
      exact (sub_nonpos.mpr he).trans (phaseInf_nonneg G)
    have hm : 0 < G.edgeFinset.card := by
      have he := hc.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at he
      omega
    by_cases htwo : Fintype.card V = 2
    · obtain ⟨e, he⟩ := card_pos.mp hm
      obtain ⟨i, j⟩ := e
      have ha : G.Adj i j := mem_edgeFinset.mp he
      have := phaseWitness_nonempty G
      rw [htwo]
      norm_num
      exact le_ciInf fun Z => Z.one_le_cost_of_adj ha
    by_cases hd : ∀ v : V, (G.induce (↑(univ.erase v) : Set V)).Connected
    · apply card_sub_one_le_phaseInf_of_deletions G (by omega) hm
      intro v
      have hv := card_vertices_erase_add_one v
      have hi := ih (Fintype.card (↑(univ.erase v) : Set V)) (by omega) _ (hd v) rfl
      rw [← hv, Nat.cast_add, Nat.cast_one]
      linarith only [hi]
    push Not at hd
    obtain ⟨u, hu⟩ := hd
    obtain ⟨U, h, hU, hH⟩ := exists_cutSide_of_not_connected_erase G u (by omega) hu
    have hi := card_pos.mpr hU
    have ho := card_pos.mpr hH
    have ha := card_exterior_add_card (insert u U)
    have hb := card_exterior_add_card U
    have hcB : Fintype.card (↑(insert u U) : Set V) = (insert u U).card := Fintype.card_coe _
    have hcH : Fintype.card (↑(univ \ U) : Set V) = (univ \ U).card := Fintype.card_coe _
    have hB := ih (insert u U).card (by omega) _ (h.connected_insert hc) hcB
    have hH' := ih (univ \ U).card (by omega) _ (h.connected_exterior hc) hcH
    have hs : ((insert u U).card : ℝ) + ((univ \ U).card : ℝ) = (Fintype.card V : ℝ) + 1 := by
      exact_mod_cast h.card_insert_add_exterior
    exact le_trans (by linarith only [hB, hH', hs]) (phaseInf_cut h)

omit [DecidableRel G.Adj] in
/-- The two-sided bound for arbitrary phases, without any triangle condition. -/
theorem min_energy_ge_card_sub_one (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (hz : ∀ v, A v v = 0) (hs : HasSupport A G) (hc : G.Connected) (hw : EdgeBound A G) :
    (Fintype.card V : ℝ) - 1 ≤ min (positiveEnergy A hA) (negativeEnergy A hA) := by
  classical
  have hl := card_sub_one_le_phaseInf G hc
  exact le_min (hl.trans (phaseInf_le_positiveEnergy G A hA hz hs hw))
    (hl.trans (phaseInf_le_negativeEnergy G A hA hz hs hw))

end PositiveSquareEnergy
