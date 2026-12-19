module

public import PositiveSquareEnergy.Cost

@[expose] public section

/-!
# Rescaling the induced realization in `lem:trial`

The increment on a block is h divided by the base modulus times the original block.
On diagonal groups this is zero. Between groups only the root entry can be nonzero.
After dividing by 1+h, each surviving base edge still has modulus at least one.
-/

namespace PositiveSquareEnergy.Realization

variable {V : Type*} {G : SimpleGraph V}

/-- Add h times the phase of each nonzero root entry, with zero increment inside groups. -/
noncomputable def increment (R : Realization G) (h : ℝ) : Matrix R.Index R.Index ℂ :=
  Matrix.of fun i j => (h / ‖R.base (R.group i) (R.group j)‖) • R.matrix i j

/-- The full matrix after increasing base moduli and dividing by 1+h. -/
noncomputable def scaledMatrix (R : Realization G) (h : ℝ) : Matrix R.Index R.Index ℂ :=
  (1 + h)⁻¹ • (R.matrix + R.increment h)

private noncomputable def factor (R : Realization G) (h : ℝ) (u v : V) : ℝ :=
  (1 + h)⁻¹ * (1 + h / ‖R.base u v‖)

private theorem factor_pos (R : Realization G) (h : ℝ) (hh : 0 ≤ h) (u v : V) :
    0 < R.factor h u v := by
  unfold factor
  positivity

private theorem scaled_apply (R : Realization G) (h : ℝ) (i j : R.Index) :
    R.scaledMatrix h i j = R.factor h (R.group i) (R.group j) • R.matrix i j := by
  simp only [scaledMatrix, Matrix.smul_apply, Matrix.add_apply, increment, Matrix.of_apply,
    factor, mul_smul, add_smul, one_smul]

private theorem scaled_ne_zero (R : Realization G) (h : ℝ) (hh : 0 ≤ h) (i j : R.Index) :
    R.scaledMatrix h i j ≠ 0 ↔ R.matrix i j ≠ 0 := by
  rw [R.scaled_apply, smul_ne_zero_iff_right (R.factor_pos h hh _ _).ne']

private theorem scaled_hermitian (R : Realization G) (h : ℝ) : (R.scaledMatrix h).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  have e : R.factor h (R.group j) (R.group i) = R.factor h (R.group i) (R.group j) := by
    have he : star (R.base (R.group i) (R.group j)) = R.base (R.group j) (R.group i) :=
      (R.hermitian.submatrix R.root).apply _ _
    rw [factor, factor, ← he, norm_star]
  rw [R.scaled_apply, R.scaled_apply, star_smul, star_trivial, e, R.hermitian.apply]

private theorem scaled_edge (R : Realization G) (h : ℝ) (hh : 0 ≤ h) (u v : V) (ha : G.Adj u v) :
    1 ≤ ‖R.scaledMatrix h (R.root u) (R.root v)‖ := by
  have hb : 1 ≤ ‖R.base u v‖ := R.edgeBound u v ha
  have hp : 0 < ‖R.base u v‖ := lt_of_lt_of_le zero_lt_one hb
  rw [R.scaled_apply, R.group_root, R.group_root, norm_smul, Real.norm_eq_abs,
    abs_of_pos (R.factor_pos h hh u v)]
  change 1 ≤ R.factor h u v * ‖R.base u v‖
  rw [factor, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hp.ne', inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity : 0 < 1 + h)).mpr (by linarith)

private theorem scaled_triangle (R : Realization G) (h : ℝ) (hh : 0 ≤ h) :
    TriangleCondition ((R.scaledMatrix h).submatrix R.root R.root) G := by
  intro u v w huv hvw hwu
  have ht : 0 ≤ (R.base u v * R.base v w * R.base w u).re := R.triangleCondition _ _ _ huv hvw hwu
  have h₁ := R.factor_pos h hh u v
  have h₂ := R.factor_pos h hh v w
  have h₃ := R.factor_pos h hh w u
  simp only [Matrix.submatrix_apply, R.scaled_apply, R.group_root, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) ht

/-- Keep every index from the selected groups and restrict the rescaled realization. -/
noncomputable def trialRealization [DecidableEq V] {G : SimpleGraph V} (R : Realization G) (S : Finset V)
    (h : ℝ) (hh : 0 ≤ h) : Realization (G.induce (S : Set V)) where
  Index := {i : R.Index // R.group i ∈ S}
  group i := ⟨R.group i.val, i.property⟩
  root v := ⟨R.root v.val, by rw [R.group_root]; exact v.property⟩
  group_root v := Subtype.ext (R.group_root v.val)
  matrix := (R.scaledMatrix h).submatrix Subtype.val Subtype.val
  hermitian := by
    exact (R.scaled_hermitian h).submatrix _
  zero_diag i := by
    change R.scaledMatrix h i.val i.val = 0
    rw [R.scaled_apply, R.zero_diag, smul_zero]
  support := by
    intro u v
    rw [SimpleGraph.induce_adj, R.support]
    exact and_congr (not_congr Subtype.val_inj) (R.scaled_ne_zero h hh _ _).symm
  edgeBound := by
    exact fun u v ha => R.scaled_edge h hh u.val v.val ha
  triangleCondition := by
    exact fun u v w => R.scaled_triangle h hh u.val v.val w.val
  cross := by
    intro i j hd hn
    have hne : R.group i.val ≠ R.group j.val := fun he => hd (Subtype.ext he)
    obtain ⟨hi, hj⟩ := R.cross i.val j.val hne ((R.scaled_ne_zero h hh _ _).mp hn)
    exact ⟨Subtype.ext hi, Subtype.ext hj⟩
  bipartite := by
    obtain ⟨c⟩ := R.bipartite
    refine ⟨⟨fun i => c i.val, ?_⟩⟩
    rintro i j ⟨hne, ⟨he, hn⟩ | ⟨he, hn⟩⟩
    · exact c.valid ⟨fun e => hne (Subtype.ext e),
        Or.inl ⟨congrArg Subtype.val he, (R.scaled_ne_zero h hh _ _).mp hn⟩⟩
    · exact c.valid ⟨fun e => hne (Subtype.ext e),
        Or.inr ⟨congrArg Subtype.val he, (R.scaled_ne_zero h hh _ _).mp hn⟩⟩

end PositiveSquareEnergy.Realization
