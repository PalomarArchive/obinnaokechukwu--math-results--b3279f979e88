module

public import PositiveSquareEnergy.Rescale

@[expose] public section

/-!
# Trial bound on induced subgraphs

The comparison in `lem:trial` uses the principal restriction of the original
negative part, scaled by 1/(1+h). Each retained group has exactly its original
indices. The two orientations of each distinct pair give the factor two in
`eq:trial`.
-/

namespace PositiveSquareEnergy.Realization

open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section Blocks

omit [Fintype V]

private noncomputable def trialGroupEquiv (R : Realization G) (S : Finset V) (h : ℝ) (hh : 0 ≤ h)
    (u : (S : Set V)) : (R.trialRealization S h hh).Group u ≃ R.Group u.val where
  toFun i := ⟨i.val.val, congrArg Subtype.val i.property⟩
  invFun i := ⟨⟨i.val, by rw [i.property]; exact u.property⟩, Subtype.ext i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem trial_block_mass (R : Realization G) (S : Finset V) (h : ℝ) (hh : 0 ≤ h)
    (B : Matrix R.Index R.Index ℂ) (u v : (S : Set V)) :
    (1 + h) ^ 2 * frobeniusSq ((R.trialRealization S h hh).block
      ((1 + h)⁻¹ • B.submatrix Subtype.val Subtype.val) u v) = frobeniusSq (R.block B u.val v.val) := by
  have cancel (z : ℂ) : (1 + h) ^ 2 * ‖(1 + h)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 := by
    have hp : 0 < 1 + h := by positivity
    rw [← mul_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  simp only [frobeniusSq, Finset.mul_sum]
  refine Fintype.sum_equiv (R.trialGroupEquiv S h hh u) _ _ fun i => ?_
  refine Fintype.sum_equiv (R.trialGroupEquiv S h hh v) _ _ fun j => ?_
  exact cancel (B i.val.val j.val.val)

omit [DecidableEq V] in
private theorem block_increment (R : Realization G) (h : ℝ) (u v : V) :
    R.block (R.increment h) u v = (h / ‖R.base u v‖) • R.block R.matrix u v := by
  ext i j
  simp only [block, Matrix.submatrix_apply, increment, Matrix.of_apply, i.property, j.property,
    Matrix.smul_apply]

omit [DecidableEq V] in
private theorem block_add_increment_diag (R : Realization G) (h : ℝ)
    (B : Matrix R.Index R.Index ℂ) (u : V) :
    R.block (B + R.increment h) u u = R.block B u u := by
  have hz : R.base u u = 0 := R.zero_diag _
  change R.block B u u + R.block (R.increment h) u u = _
  rw [R.block_increment, hz, norm_zero, div_zero, zero_smul, add_zero]

/-- For distinct groups, the increment has norm h on edges and zero on nonedges. -/
theorem norm_block_increment [DecidableRel G.Adj] (R : Realization G)
    (h : ℝ) (hh : 0 ≤ h) (u v : V) (huv : u ≠ v) :
    ‖R.block (R.increment h) u v‖ = if G.Adj u v then h else 0 := by
  have hm : ‖R.block R.matrix u v‖ = ‖R.base u v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← frobeniusSq_eq_norm_sq]
    exact R.sum_group_norm_sq u v huv
  rw [R.block_increment, norm_smul, hm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  split
  · rename_i ha
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((R.support u v).mp ha).2)
  · rename_i ha
    have hz : R.base u v = 0 := by
      by_contra hn
      exact ha ((R.support u v).mpr ⟨huv, hn⟩)
    rw [hz, norm_zero, mul_zero]

end Blocks

/-- The attachment weight scales uniformly because the increment vanishes inside groups. -/
theorem trialRealization_attachmentWeight {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (R : Realization G) (S : Finset V)
    (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * (R.trialRealization S h hh).attachmentWeight =
      ∑ u ∈ S, R.attachmentWeightAt u := by
  rw [attachmentWeight, Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hb := R.trial_block_mass S h hh (R.matrix + R.increment h) u u
  rw [R.block_add_increment_diag] at hb
  unfold attachmentWeightAt
  rw [← mul_div_assoc]
  exact congrArg (fun x : ℝ => x / 2) hb

/-- Restrict and scale the negative part to obtain the cone estimate in `lem:trial`. -/
theorem trial_cone_bound (R : Realization G) (S : Finset V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * attachmentInf (G.induce (S : Set V)) ≤
      (∑ u ∈ S, ∑ v ∈ S, frobeniusSq (R.block (R.matrix⁺ + R.increment h) u v)) -
        ∑ u ∈ S, R.attachmentWeightAt u := by
  let Q := R.trialRealization S h hh
  let e : Q.Index → R.Index := Subtype.val
  let Y := (1 + h)⁻¹ • R.matrix⁻.submatrix e e
  have hy : Y.PosSemidef :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg R.matrix)).submatrix e).smul
      (by positivity : 0 ≤ (1 + h)⁻¹)
  have hsum : Q.matrix + Y = (1 + h)⁻¹ • (R.matrix⁺ + R.increment h).submatrix e e := by
    have he : R.matrix + R.matrix⁻ = R.matrix⁺ :=
      (sub_eq_iff_eq_add.mp (CFC.posPart_sub_negPart R.matrix R.hermitian.isSelfAdjoint)).symm
    rw [← he, add_right_comm R.matrix R.matrix⁻ (R.increment h)]
    exact (smul_add (1 + h)⁻¹ ((R.matrix + R.increment h).submatrix e e)
      (R.matrix⁻.submatrix e e)).symm
  have hm : (1 + h) ^ 2 * frobeniusSq (Q.matrix + Y) =
      ∑ u ∈ S, ∑ v ∈ S, frobeniusSq (R.block (R.matrix⁺ + R.increment h) u v) := by
    rw [hsum, ← Q.sum_frobeniusSq_block, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun v _ => R.trial_block_mass S h hh _ u v
  have hc := positiveEnergy_le_frobeniusSq_add Q.matrix Q.hermitian Y hy
  calc
    _ ≤ (1 + h) ^ 2 * Q.cost := mul_le_mul_of_nonneg_left Q.attachmentInf_le (sq_nonneg _)
    _ ≤ (1 + h) ^ 2 * (frobeniusSq (Q.matrix + Y) - Q.attachmentWeight) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hc le_rfl) (sq_nonneg _)
    _ = _ := by rw [mul_sub, hm, R.trialRealization_attachmentWeight S h hh]

/-- The full induced-subgraph estimate `eq:trial`, summing ordered distinct pairs in S. -/
theorem trial [DecidableRel G.Adj] (R : Realization G) (S : Finset V) (h : ℝ) (hh : 0 ≤ h) :
    (1 + h) ^ 2 * attachmentInf (G.induce (S : Set V)) ≤
      (∑ v ∈ S, R.residual v) +
        ∑ u ∈ S, ∑ v ∈ S.erase u, (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2 := by
  have hoff (u v : V) (huv : u ≠ v) :
      frobeniusSq (R.block (R.matrix⁺ + R.increment h) u v) ≤
        (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2 := by
    rw [frobeniusSq_eq_norm_sq, ← R.norm_block_increment h hh u v huv]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (R.block R.matrix⁺ u v) (R.block (R.increment h) u v)) _
  have row (u : V) (hu : u ∈ S) :
      (∑ v ∈ S, frobeniusSq (R.block (R.matrix⁺ + R.increment h) u v)) - R.attachmentWeightAt u ≤
        R.residual u + ∑ v ∈ S.erase u, (R.blockNorm u v + if G.Adj u v then h else 0) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hu, R.block_add_increment_diag, add_sub_right_comm]
    exact add_le_add le_rfl (Finset.sum_le_sum fun v hv => hoff u v (Ne.symm (Finset.mem_erase.mp hv).1))
  apply (R.trial_cone_bound S h hh).trans
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum row

end PositiveSquareEnergy.Realization
