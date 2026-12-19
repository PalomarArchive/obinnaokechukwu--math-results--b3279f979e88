module

public import PositiveSquareEnergy.RankOneAdjacency
public import PositiveSquareEnergy.RandicDefect

@[expose] public section

/-! # Complete graphs and the all-negative signing

A rank-one scalar shift determines both complete-graph spectra. The
negative signing satisfies the modulus hypothesis and violates the
triangle hypothesis of the strict Hermitian gap.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix

private theorem spectrum_of_shift_rank_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℂ) (hA : A.IsHermitian) (ht : A.trace = 0) (b : ℝ) (hb : b ≠ 0)
    (hr : (A + (b : ℂ) • 1).rank ≤ 1) :
    ∃ j : V, hA.eigenvalues j = ((Fintype.card V : ℝ) - 1) * b ∧
      ∀ i, i ≠ j → hA.eigenvalues i = -b := by
  have hsum := sum_eigenvalues_eq_zero A hA ht
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hex : ∃ j : V, hA.eigenvalues j ≠ -b := by
    by_contra! h
    simp_rw [h] at hsum
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    exact mul_ne_zero (Nat.cast_pos.mpr hn).ne' (neg_ne_zero.mpr hb) hsum
  obtain ⟨j, hj⟩ := hex
  rw [rank_add_scalar_eq_card_eigenvalues_ne _ hA] at hr
  have h (i : V) (hi : i ≠ j) : hA.eigenvalues i = -b := by
    by_contra hne
    exact hi (congrArg Subtype.val (Fintype.card_le_one_iff.mp hr ⟨i, hne⟩ ⟨j, hj⟩))
  refine ⟨j, ?_, h⟩
  have he : (∑ i ∈ univ.erase j, hA.eigenvalues i) = ((Fintype.card V : ℝ) - 1) * -b := by
    rw [sum_congr rfl (g := fun _ => -b) (fun i hi => h i (mem_erase.mp hi).1), sum_const,
      nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hn, Nat.cast_one]
  rw [← sum_erase_add _ _ (mem_univ j), he] at hsum
  linarith

variable (V : Type*) [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem neg_adjMatrix_complete :
    -(⊤ : SimpleGraph V).adjMatrix ℂ =
      1 - vecMulVec (fun _ : V => (1 : ℂ)) (star (fun _ : V => (1 : ℂ))) := by
  ext i j
  by_cases he : i = j <;> simp [vecMulVec_apply, he]

theorem adjEigenvalues_complete [Nonempty V] :
    ∃ j : V, ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).eigenvalues j = (Fintype.card V : ℝ) - 1 ∧
      ∀ i, i ≠ j → ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).eigenvalues i = -1 := by
  have hs : (⊤ : SimpleGraph V).adjMatrix ℂ + ((1 : ℝ) : ℂ) • 1 =
      vecMulVec (fun _ : V => (1 : ℂ)) (star (fun _ : V => (1 : ℂ))) := by
    rw [Complex.ofReal_one, one_smul, add_comm, ← sub_neg_eq_add, neg_adjMatrix_complete, sub_sub_cancel]
  have hr := hs.symm ▸ rank_vecMulVec_le (fun _ : V => (1 : ℂ)) (star (fun _ : V => (1 : ℂ)))
  simpa only [mul_one] using spectrum_of_shift_rank_le_one _
    ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ) (by simp [Matrix.trace]) 1 one_ne_zero hr

theorem neg_adjEigenvalues_complete [Nonempty V] :
    ∃ j : V, ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).neg.eigenvalues j =
      1 - (Fintype.card V : ℝ) ∧
      ∀ i, i ≠ j → ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).neg.eigenvalues i = 1 := by
  have hs : -(⊤ : SimpleGraph V).adjMatrix ℂ + ((-1 : ℝ) : ℂ) • 1 =
      vecMulVec (fun _ : V => (-1 : ℂ)) (star (fun _ : V => (1 : ℂ))) := by
    rw [neg_adjMatrix_complete, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      ← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]
    ext i j
    simp [vecMulVec_apply]
  have hr := hs.symm ▸ rank_vecMulVec_le (fun _ : V => (-1 : ℂ)) (star (fun _ : V => (1 : ℂ)))
  simpa only [mul_neg_one, neg_sub, neg_neg] using spectrum_of_shift_rank_le_one _
    ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).neg (by simp [Matrix.trace]) (-1) (by norm_num) hr

theorem graphPositiveEnergy_complete [Nonempty V] :
    graphPositiveEnergy (⊤ : SimpleGraph V) = ((Fintype.card V : ℝ) - 1) ^ 2 := by
  obtain ⟨j, hj, h⟩ := adjEigenvalues_complete V
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  unfold graphPositiveEnergy positiveEnergy
  rw [sum_eq_single j]
  · rw [hj]
    split
    · rfl
    · rename_i hle
      rw [show (Fintype.card V : ℝ) - 1 = 0 by linarith]
      norm_num
  · intro i _ hi
    rw [h i hi]
    norm_num
  · simp

theorem positiveEnergy_neg_complete [Nonempty V] :
    positiveEnergy (-(⊤ : SimpleGraph V).adjMatrix ℂ) ((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).neg =
      (Fintype.card V : ℝ) - 1 := by
  obtain ⟨j, hj, h⟩ := neg_adjEigenvalues_complete V
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  unfold positiveEnergy
  rw [← sum_erase_add _ _ (mem_univ j), hj, ite_eq_right (show ¬ (0 : ℝ) < 1 - Fintype.card V by linarith),
    add_zero]
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (by
    intro i hi
    rw [h i (mem_erase.mp hi).1]
    norm_num)]
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hn,
    Nat.cast_one]

theorem randicIndex_complete (hn : 2 ≤ Fintype.card V) :
    randicIndex (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) / 2 := by
  have hr : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := complete_graph_degree
  linarith only [twice_randicIndex_eq_card_of_regular _ hr (by omega)]

private theorem not_triangleCondition_neg_complete (hn : 3 ≤ Fintype.card V) :
    ¬TriangleCondition (-(⊤ : SimpleGraph V).adjMatrix ℂ) ⊤ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := V) (by simpa)
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  have h20 : e 2 ≠ e 0 := e.injective.ne (by decide)
  intro ht
  have h := ht _ _ _ h01 h12 h20
  norm_num [h01, h12, h20] at h

theorem all_negative_complete_counterexample (hn : 4 ≤ Fintype.card V) :
    let G := (⊤ : SimpleGraph V)
    let A := -G.adjMatrix ℂ
    A.IsHermitian ∧ (∀ i, A i i = 0) ∧ HasSupport A G ∧ G.Connected ∧
      Fintype.card V + 1 ≤ G.edgeFinset.card ∧ (∀ u v, G.Adj u v → A u v = -1) ∧
      EdgeBound A G ∧ ¬TriangleCondition A G ∧
      positiveEnergy A (G.isHermitian_adjMatrix ℂ).neg = (Fintype.card V : ℝ) - 1 ∧
      ¬ (Fintype.card V : ℝ) + 1 / 16 < positiveEnergy A (G.isHermitian_adjMatrix ℂ).neg := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsign (u v : V) (h : (⊤ : SimpleGraph V).Adj u v) :
      (-(⊤ : SimpleGraph V).adjMatrix ℂ) u v = -1 := by
    change u ≠ v at h
    simp [h]
  have he := positiveEnergy_neg_complete V
  refine ⟨((⊤ : SimpleGraph V).isHermitian_adjMatrix ℂ).neg, by simp, ?_, connected_top, ?_,
    hsign, ?_, not_triangleCondition_neg_complete V (by omega), he, ?_⟩
  · intro u v
    by_cases huv : u = v <;> simp [huv]
  · rw [card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
    have h := Nat.mul_le_mul_left (Fintype.card V) (show 3 ≤ Fintype.card V - 1 by omega)
    omega
  · intro u v h
    rw [hsign u v h]
    simp
  · rw [he]
    linarith

end PositiveSquareEnergy
