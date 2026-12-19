module

public import PositiveSquareEnergy.Cone
public import PositiveSquareEnergy.PhaseWitness

@[expose] public section

/-!
# From a cone witness to a witness for arbitrary phases

Take squared entry norms and shift nonedge mass to the diagonal by a
positive semidefinite weighted Laplacian. The new objective bounds both
energy signs from below, independently of triangle phases.
-/

namespace PositiveSquareEnergy

open Matrix Finset
open scoped ComplexOrder

variable {V : Type*} [Fintype V]

/-- The real squared entry norms form a positive semidefinite matrix. -/
theorem posSemidef_norm_sq_entries (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    (Matrix.of fun i j => ‖Y i j‖ ^ 2 : Matrix V V ℝ).PosSemidef := by
  have he (i j : V) : (Y ⊙ Yᵀ) i j = ((‖Y i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hadamard_apply, transpose_apply, ← hY.isHermitian.apply j i, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine Matrix.IsHermitian.ext_iff.mpr fun i j => ?_
    rw [of_apply, of_apply, star_trivial, ← hY.isHermitian.apply j i, norm_star]
  · intro x
    rw [← Complex.zero_le_real]
    have hp := (hY.hadamard hY.transpose).dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    simp only [dotProduct, mulVec, of_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, he] at hp ⊢
    exact hp

section Transfer

variable [DecidableEq V]

/-- Both orientations of each pair occur in the weighted Laplacian form. -/
theorem dotProduct_weighted_laplacian (N : Matrix V V ℝ)
    (hs : ∀ i j, N i j = N j i) (x : V → ℝ) :
    star x ⬝ᵥ (diagonal (fun i => ∑ j, N i j) - N) *ᵥ x =
      (∑ i, ∑ j, N i j * (x i - x j) ^ 2) / 2 := by
  let p (i j : V) := N i j * (x i - x j) * x i
  have hexp : star x ⬝ᵥ (diagonal (fun i => ∑ j, N i j) - N) *ᵥ x =
      ∑ i, ∑ j, p i j := by
    rw [sub_mulVec]
    unfold dotProduct
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, mulVec_diagonal, Pi.star_apply, star_trivial]
    simp only [mulVec, dotProduct, sum_mul, mul_sub, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by dsimp [p]; ring
  rw [hexp, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp [p]
  rw [hs j i]
  ring

theorem posSemidef_weighted_laplacian (N : Matrix V V ℝ)
    (hs : ∀ i j, N i j = N j i) (hn : ∀ i j, 0 ≤ N i j) :
    (diagonal (fun i => ∑ j, N i j) - N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine Matrix.IsHermitian.ext_iff.mpr fun i j => ?_
    by_cases h : i = j
    · subst j
      exact star_trivial _
    simp [h, Ne.symm h, hs j i]
  · intro x
    rw [dotProduct_weighted_laplacian N hs]
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hn i j) (sq_nonneg _)) (by norm_num)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Send both orientations of each nonedge to their respective diagonal entries. -/
noncomputable def transferNonedges (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    PhaseWitness G where
  matrix := Matrix.of fun i j =>
    if i = j then ∑ k, if G.Adj i k then 0 else ‖Y i k‖ ^ 2
    else if G.Adj i j then ‖Y i j‖ ^ 2 else 0
  posSemidef := by
    let B : Matrix V V ℝ := Matrix.of fun i j => ‖Y i j‖ ^ 2
    let N : Matrix V V ℝ := Matrix.of fun i j => if G.Adj i j then 0 else B i j
    have hs (i j : V) : N i j = N j i := by
      have hn : ‖Y j i‖ = ‖Y i j‖ := by rw [← hY.isHermitian.apply j i, norm_star]
      simp only [N, B, of_apply, G.adj_comm i j, hn]
    have hn (i j : V) : 0 ≤ N i j := by
      dsimp [N, B]
      split <;> positivity
    have hB : B.PosSemidef := posSemidef_norm_sq_entries Y hY
    convert hB.add (posSemidef_weighted_laplacian N hs hn) using 1
    ext i j
    by_cases he : i = j
    · subst j
      simp [B, N]
    · by_cases ha : G.Adj i j <;> simp [B, N, he, ha]
  entry_nonneg i j := by
    rw [of_apply]
    split
    · exact sum_nonneg fun _ _ => by split <;> positivity
    · split <;> positivity
  nonedge i j hne hn := by simp [hne, hn]

theorem transferNonedges_diag (Y : Matrix V V ℂ) (hY : Y.PosSemidef) (i : V) :
    (transferNonedges G Y hY).matrix i i =
      ∑ j, if G.Adj i j then 0 else ‖Y i j‖ ^ 2 := by
  simp [transferNonedges]

theorem transferNonedges_edge (Y : Matrix V V ℂ) (hY : Y.PosSemidef)
    {i j : V} (h : G.Adj i j) :
    (transferNonedges G Y hY).matrix i j = ‖Y i j‖ ^ 2 := by
  simp [transferNonedges, h.ne, h]

/-- The transferred objective is bounded by the full cone trial, without a triangle condition. -/
theorem transferNonedges_cost_le (A : Matrix V V ℂ)
    (hz : ∀ v, A v v = 0) (hs : HasSupport A G) (hw : EdgeBound A G)
    (Y : Matrix V V ℂ) (hY : Y.PosSemidef) :
    (transferNonedges G Y hY).cost ≤ frobeniusSq (A + Y) := by
  rw [PhaseWitness.cost, Matrix.trace, frobeniusSq, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply, transferNonedges_diag, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply, PhaseWitness.defect]
  by_cases h : G.Adj i j
  · rw [ite_eq_left h, zero_add, ite_eq_left h, transferNonedges_edge G Y hY h,
      Real.sqrt_sq (norm_nonneg _)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    refine max_le ?_ (norm_nonneg _)
    have hnorm := norm_sub_norm_le (A i j) (-(Y i j))
    rw [norm_neg, sub_neg_eq_add] at hnorm
    exact le_trans (sub_le_sub (hw i j h) le_rfl) hnorm
  · have ha : A i j = 0 := by
      by_cases he : i = j
      · subst j
        exact hz i
      by_contra hne
      exact h ((hs _ _).mpr ⟨he, hne⟩)
    simp [h, ha]

end Transfer

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

theorem phaseInf_le_positiveEnergy (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (hz : ∀ v, A v v = 0) (hs : HasSupport A G) (hw : EdgeBound A G) :
    phaseInf G ≤ positiveEnergy A hA := by
  obtain ⟨Y, hY, _, _, hmin⟩ := exists_cone_minimizer A hA
  exact (transferNonedges G Y hY).phaseInf_le.trans
    ((transferNonedges_cost_le G A hz hs hw Y hY).trans_eq hmin)

theorem phaseInf_le_negativeEnergy (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (hz : ∀ v, A v v = 0) (hs : HasSupport A G) (hw : EdgeBound A G) :
    phaseInf G ≤ negativeEnergy A hA := by
  rw [negativeEnergy_eq_positiveEnergy_neg]
  refine phaseInf_le_positiveEnergy G (-A) hA.neg ?_ ?_ ?_
  · intro v
    simp [hz]
  · intro i j
    simpa using hs i j
  · intro i j h
    simpa using hw i j h

end PositiveSquareEnergy
